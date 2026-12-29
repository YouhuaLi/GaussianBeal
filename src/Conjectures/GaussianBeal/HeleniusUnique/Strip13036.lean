import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t036 : Box := ⟨8,2,5792,
  [ test 5792 13 8 0x1294,
    test 5792 457 348 0xa61e4c7842660c211065d46e0d070c020743361030155944062010124209b4ac400344c01c8839520c02e40c024445b1607800496728418ae7,
    test 5792 337 148 0x406d045c4b5f0e462283e8a4c2001239a103f261160243c558b009124809a924011008002e0449386a32,
    test 5792 397 334 0x1a06113ef08519400600b6106149094e60474a3881cc1b0302924f203c801cb8c629211320452cc2c8c4538e0018111100c,
    test 5792 157 129 0x4139428e6642000ac312b190358c060f69180a0,
    test 5792 157 28 0x11f6a13211a52854025920105152122391d00423,
    test 5792 109 76 0x118795507110882c9838441c12c0,
    test 5792 109 33 0x1f1804008511baa01f28800ac16c,
    test 5792 97 75 0x280a8215049a077d23011b48,
    test 5792 97 22 0x4040c841834f10e1cc528169,
    test 5792 73 46 0x4884b2125e19c41089,
    test 5792 73 27 0x242e91709b220111c2,
    test 5792 61 50 0x327e49203c9f030,
    test 5792 61 11 0x1000068b043ad00,
    test 5792 37 31 0x95881b700,
    test 5792 37 6 0x6d5c14012 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_0 : check t036 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_724 : check t036 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_1448 : check t036 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_2172 : check t036 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_2896 : check t036 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_3620 : check t036 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_4344 : check t036 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_5068 : check t036 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_5792 : check t036 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_6516 : check t036 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_7240 : check t036 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_7964 : check t036 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_8688 : check t036 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_9412 : check t036 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_10136 : check t036 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t036_10860 : check t036 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t036_ok : covered t036 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t036_0 t036_724) (join (m:=724) (n:=724) t036_1448 t036_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t036_2896 t036_3620) (join (m:=724) (n:=724) t036_4344 t036_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t036_5792 t036_6516) (join (m:=724) (n:=724) t036_7240 t036_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t036_8688 t036_9412) (join (m:=724) (n:=725) t036_10136 t036_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t037 : Box := ⟨8,3,9912,
  [ test 9912 229 122 0x9ae00131c872200db1380f1410a103f28c31f0621041901641c4c1201,
    test 9912 373 269 0x1f1a82a610460d1732540f44c548e8424474a2b38a10864018700c72040504439482c0b5c324820254428802c4d40,
    test 9912 349 213 0xa08600282ac00022c28180373500827adc320a0d8a92d2850b780bd088dcf0953810cc019c83a51c02400c,
    test 9912 193 112 0x12d04a82a0845748207b31092a044562402648023182989ad,
    test 9912 421 29 0x1000182de692086204008884b000a218f2032a0000d9146b1100c8125782228100451810040060570048559d212f4021d99e40088,
    test 9912 157 129 0x4139428e6642000ac312b190358c060f69180a0,
    test 9912 157 28 0x10913a42842e1300c10445188400d6849576181f,
    test 9912 109 76 0x106220a0703540119930eb130a1a,
    test 9912 109 33 0x1456c408d0c520c091610d801ce1,
    test 9912 97 75 0x83184ac267800185c7168114,
    test 9912 97 22 0x10a01172063a6d2d3c0928040,
    test 9912 73 46 0x147811a48004962078b,
    test 9912 73 27 0x1063020c40971995740,
    test 9912 61 50 0x680850402141286,
    test 9912 61 11 0x18d16be0182409ed,
    test 9912 37 31 0x440632c2b,
    test 9912 37 6 0x1710140e15 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_0 : check t037 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_619 : check t037 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_1239 : check t037 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_1858 : check t037 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_2478 : check t037 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_3097 : check t037 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_3717 : check t037 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_4336 : check t037 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_4956 : check t037 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_5575 : check t037 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_6195 : check t037 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_6814 : check t037 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_7434 : check t037 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_8053 : check t037 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_8673 : check t037 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_9292 : check t037 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_9912 : check t037 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_10531 : check t037 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_11151 : check t037 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_11770 : check t037 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_12390 : check t037 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_13009 : check t037 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_13629 : check t037 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_14248 : check t037 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_14868 : check t037 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_15487 : check t037 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_16107 : check t037 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_16726 : check t037 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_17346 : check t037 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_17965 : check t037 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_18585 : check t037 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t037_19205 : check t037 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t037_ok : covered t037 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t037_0 t037_619) (join (m:=619) (n:=620) t037_1239 t037_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t037_2478 t037_3097) (join (m:=619) (n:=620) t037_3717 t037_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t037_4956 t037_5575) (join (m:=619) (n:=620) t037_6195 t037_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t037_7434 t037_8053) (join (m:=619) (n:=620) t037_8673 t037_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t037_9912 t037_10531) (join (m:=619) (n:=620) t037_11151 t037_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t037_12390 t037_13009) (join (m:=619) (n:=620) t037_13629 t037_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t037_14868 t037_15487) (join (m:=619) (n:=620) t037_16107 t037_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t037_17346 t037_17965) (join (m:=620) (n:=620) t037_18585 t037_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t038 : Box := ⟨8,4,5792,
  [ test 5792 13 8 0x4f,
    test 5792 313 25 0x208b01a74200d1a6e03c7004f31a8c2cb4a9044a20a20211be01162960010e4da2417619810040,
    test 5792 373 104 0x1228e82241e0022214da0081828cb8345a980050c2d27191123002c2e062a85a0b182830a3dc1e0025410068b6e168,
    test 5792 181 19 0x108c12281318401c684004839a7a624501d0450a068504,
    test 5792 157 129 0x858f09621048a21c443a2be20920405488e4432,
    test 5792 157 28 0x1d2ba643180ca741c081c10101206eb5600a0320,
    test 5792 109 76 0x474114010332a8d02dcc9806390,
    test 5792 109 33 0x80c781e669c42e8101114867002,
    test 5792 97 75 0x1744b5223802140400d72063a,
    test 5792 97 22 0x112c911250190e011510a30bd,
    test 5792 73 46 0x44208e61e921348449,
    test 5792 73 27 0x34899a81a69c0c841,
    test 5792 61 50 0x18520a1008284058,
    test 5792 61 11 0x970e154000921,
    test 5792 37 31 0x1961184a22,
    test 5792 37 6 0x42650a316 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_0 : check t038 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_724 : check t038 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_1448 : check t038 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_2172 : check t038 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_2896 : check t038 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_3620 : check t038 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_4344 : check t038 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_5068 : check t038 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_5792 : check t038 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_6516 : check t038 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_7240 : check t038 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_7964 : check t038 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_8688 : check t038 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_9412 : check t038 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_10136 : check t038 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t038_10860 : check t038 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t038_ok : covered t038 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t038_0 t038_724) (join (m:=724) (n:=724) t038_1448 t038_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t038_2896 t038_3620) (join (m:=724) (n:=724) t038_4344 t038_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t038_5792 t038_6516) (join (m:=724) (n:=724) t038_7240 t038_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t038_8688 t038_9412) (join (m:=724) (n:=725) t038_10136 t038_10860))))

end GBStrip
