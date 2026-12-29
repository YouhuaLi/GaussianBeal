import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t102 : Box := ⟨14,2,5792,
  [ test 5792 193 112 0x2a515514801014c671721025782c530802d0029407a90e8a,
    test 5792 457 109 0x60b9228218e41045331002460027b102001e089260ca12b10cd00b80c2460175a5bc8cf15d482d442aa19e964418930c38520082c83402038,
    test 5792 421 29 0x4a8b728000e07440d8a0004902c2342d1088409225238414884d54acc81a410d022010c32001840010a6420c00c32054a00491472,
    test 5792 181 162 0x44d64e822001b0880048000001000100120a300000,
    test 5792 157 129 0x4139428e6642000ac312b190358c060f69180a0,
    test 5792 157 28 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 5792 109 76 0x11a018a2825a5a502188e882b0a4,
    test 5792 109 33 0x12982406a5420644ec15e0968c,
    test 5792 97 75 0xc464d8520234845506140437,
    test 5792 97 22 0xa205a38e860007990d486304,
    test 5792 73 46 0x3d024a109c08c9b814,
    test 5792 73 27 0x6830a08a43ca978042,
    test 5792 61 50 0x782851ca25ff697,
    test 5792 61 11 0x680850402141286,
    test 5792 37 31 0xc2024559a,
    test 5792 37 6 0x1710140e15 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_0 : check t102 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_724 : check t102 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_1448 : check t102 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_2172 : check t102 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_2896 : check t102 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_3620 : check t102 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_4344 : check t102 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_5068 : check t102 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_5792 : check t102 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_6516 : check t102 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_7240 : check t102 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_7964 : check t102 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_8688 : check t102 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_9412 : check t102 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_10136 : check t102 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t102_10860 : check t102 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t102_ok : covered t102 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t102_0 t102_724) (join (m:=724) (n:=724) t102_1448 t102_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t102_2896 t102_3620) (join (m:=724) (n:=724) t102_4344 t102_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t102_5792 t102_6516) (join (m:=724) (n:=724) t102_7240 t102_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t102_8688 t102_9412) (join (m:=724) (n:=725) t102_10136 t102_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t103 : Box := ⟨14,3,9912,
  [ test 9912 181 19 0x169176885cce99e6d4ca40e2bd01664f90fe462010f53f,
    test 9912 421 29 0xa020a2522a508931a07045e0e450c25b03200dc888c14009081d5a90040090822d44e8140b8454850e5103fb0304023d049d23100,
    test 9912 193 112 0x1c85a6d2c704184000aa130097d19a10e518021b01e161008,
    test 9912 229 122 0x1cc11742024a14a219e812680e536058550c2f3320109e22000f030c00,
    test 9912 313 288 0x81a0482c08465208b09224037070d383acb58050084658858581b858150914800c06643aacc263,
    test 9912 421 392 0x8ad64880143c4288540141011100449e0189401001230b4600a0c0490050691ceb28028c0c088800213a00ab2c5028021be480752,
    test 9912 157 129 0x460621c224c825691384416a68c144802e2032e,
    test 9912 157 28 0x1e061baa485ac00846288820c0321d0850972243,
    test 9912 109 76 0xa2aad19c12618d013817040a808,
    test 9912 109 33 0xc144244214166ea0cb08593069,
    test 9912 97 75 0x5a0528ce1c23cb06084c0809,
    test 9912 97 22 0x171813ac0080a1007112b48ba,
    test 9912 73 46 0x1c41a02ba1528501258,
    test 9912 73 27 0x1815450088c5e609039,
    test 9912 61 50 0x6ac956ff7961f86,
    test 9912 61 11 0x327e49203c9f030,
    test 9912 37 31 0x95881b700,
    test 9912 37 6 0x42650a316 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_0 : check t103 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_619 : check t103 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_1239 : check t103 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_1858 : check t103 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_2478 : check t103 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_3097 : check t103 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_3717 : check t103 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_4336 : check t103 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_4956 : check t103 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_5575 : check t103 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_6195 : check t103 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_6814 : check t103 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_7434 : check t103 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_8053 : check t103 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_8673 : check t103 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_9292 : check t103 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_9912 : check t103 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_10531 : check t103 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_11151 : check t103 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_11770 : check t103 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_12390 : check t103 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_13009 : check t103 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_13629 : check t103 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_14248 : check t103 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_14868 : check t103 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_15487 : check t103 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_16107 : check t103 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_16726 : check t103 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_17346 : check t103 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_17965 : check t103 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_18585 : check t103 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t103_19205 : check t103 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t103_ok : covered t103 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t103_0 t103_619) (join (m:=619) (n:=620) t103_1239 t103_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t103_2478 t103_3097) (join (m:=619) (n:=620) t103_3717 t103_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t103_4956 t103_5575) (join (m:=619) (n:=620) t103_6195 t103_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t103_7434 t103_8053) (join (m:=619) (n:=620) t103_8673 t103_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t103_9912 t103_10531) (join (m:=619) (n:=620) t103_11151 t103_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t103_12390 t103_13009) (join (m:=619) (n:=620) t103_13629 t103_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t103_14868 t103_15487) (join (m:=619) (n:=620) t103_16107 t103_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t103_17346 t103_17965) (join (m:=620) (n:=620) t103_18585 t103_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t104 : Box := ⟨14,4,5792,
  [ test 5792 193 81 0x11031540220477282040c13982541c102783130f640956916,
    test 5792 229 107 0x38a4907022c89432910219c82b15f80ca3a0800482891cc02450a9915,
    test 5792 181 19 0x5418801202514000401a8000480181082000061000030,
    test 5792 157 129 0x10913a42842e1300c10445188400d6849576181f,
    test 5792 157 28 0x1301401ab5d81202020e040e0b94c063099752e,
    test 5792 109 76 0x901e16125027445a90528cc8144,
    test 5792 109 33 0x139f34068cc0100080c82ab4055c,
    test 5792 97 75 0x805240f2d2d971813a20142,
    test 5792 97 22 0x15c893ea601044f900000e12a,
    test 5792 73 46 0x110003e8a0284799949,
    test 5792 73 27 0xe4392a60504f801025,
    test 5792 61 50 0x2d708345800020,
    test 5792 61 11 0x40160e410100b23,
    test 5792 37 31 0x440632c2b,
    test 5792 37 6 0x24b049887 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_0 : check t104 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_724 : check t104 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_1448 : check t104 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_2172 : check t104 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_2896 : check t104 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_3620 : check t104 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_4344 : check t104 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_5068 : check t104 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_5792 : check t104 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_6516 : check t104 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_7240 : check t104 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_7964 : check t104 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_8688 : check t104 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_9412 : check t104 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_10136 : check t104 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t104_10860 : check t104 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t104_ok : covered t104 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t104_0 t104_724) (join (m:=724) (n:=724) t104_1448 t104_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t104_2896 t104_3620) (join (m:=724) (n:=724) t104_4344 t104_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t104_5792 t104_6516) (join (m:=724) (n:=724) t104_7240 t104_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t104_8688 t104_9412) (join (m:=724) (n:=725) t104_10136 t104_10860))))

end GBStrip
