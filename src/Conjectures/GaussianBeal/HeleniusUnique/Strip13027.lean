import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t027 : Box := ⟨7,1,5792,
  [ test 5792 181 162 0x12c4080831aa0dc680c3c0a0230b5443007a4241006108,
    test 5792 13 5 0x1c81,
    test 5792 241 177 0x3a3cd70c4eaae29f197ff12167d20252c239b5221694d48a82063dc28201,
    test 5792 421 29 0x1422818340c0800301c1d00e28000134700011402a090600958a882b1918224a03d051c1bc402c187102c4030b4940963d00906021,
    test 5792 157 129 0x460621c224c825691384416a68c144802e2032e,
    test 5792 157 28 0x4139428e6642000ac312b190358c060f69180a0,
    test 5792 109 76 0x31cc13cc900918b9094a0091426,
    test 5792 109 33 0x380ce61914aa261029e93060a00,
    test 5792 97 75 0x25afc13a00705880020485ea,
    test 5792 97 22 0x190c556b1012880f628814034,
    test 5792 73 46 0x98450b881480872ec8,
    test 5792 73 27 0x1a087b10842af088c80,
    test 5792 61 50 0x425608601900222,
    test 5792 61 11 0x101a12114c084018,
    test 5792 37 31 0x24b049887,
    test 5792 37 6 0x90ad34890 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_0 : check t027 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_724 : check t027 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_1448 : check t027 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_2172 : check t027 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_2896 : check t027 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_3620 : check t027 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_4344 : check t027 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_5068 : check t027 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_5792 : check t027 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_6516 : check t027 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_7240 : check t027 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_7964 : check t027 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_8688 : check t027 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_9412 : check t027 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_10136 : check t027 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t027_10860 : check t027 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t027_ok : covered t027 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t027_0 t027_724) (join (m:=724) (n:=724) t027_1448 t027_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t027_2896 t027_3620) (join (m:=724) (n:=724) t027_4344 t027_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t027_5792 t027_6516) (join (m:=724) (n:=724) t027_7240 t027_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t027_8688 t027_9412) (join (m:=724) (n:=725) t027_10136 t027_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t028 : Box := ⟨7,2,9912,
  [ test 9912 13 5 0x1628,
    test 9912 313 288 0x14c38c38e0c085171049c0000aa09e652601743029004a917604a0a00b2b4c02382a941684482ba,
    test 9912 229 107 0xc81628681022229312c1c889b0561247c3b11850a042d4242c0411097,
    test 9912 193 112 0x16713c04a95958003bc10058a3604084042e40f4c3402a830,
    test 9912 241 64 0x180c200181042450d0c040e64ca23d0b8404852010108cb7c6a1980101089,
    test 9912 157 129 0x110802e2711212a2820126900a85296213215be3,
    test 9912 157 28 0x858f09621048a21c443a2be20920405488e4432,
    test 9912 109 76 0x247610086c3848966017488a612,
    test 9912 109 33 0x2a62200527899c800c785549504,
    test 9912 97 75 0x6436c1c43420607044a254a2,
    test 9912 97 22 0x10b3a80a26394804c21cb1009,
    test 9912 73 46 0x3131cd2224049e210c,
    test 9912 73 27 0x1d24201614dc340a64,
    test 9912 61 50 0x20078b00a4d10,
    test 9912 61 11 0xcc8190de43606c6,
    test 9912 37 31 0x42650a316,
    test 9912 37 6 0x1cc8660244 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_0 : check t028 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_619 : check t028 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_1239 : check t028 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_1858 : check t028 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_2478 : check t028 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_3097 : check t028 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_3717 : check t028 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_4336 : check t028 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_4956 : check t028 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_5575 : check t028 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_6195 : check t028 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_6814 : check t028 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_7434 : check t028 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_8053 : check t028 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_8673 : check t028 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_9292 : check t028 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_9912 : check t028 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_10531 : check t028 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_11151 : check t028 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_11770 : check t028 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_12390 : check t028 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_13009 : check t028 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_13629 : check t028 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_14248 : check t028 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_14868 : check t028 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_15487 : check t028 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_16107 : check t028 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_16726 : check t028 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_17346 : check t028 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_17965 : check t028 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_18585 : check t028 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t028_19205 : check t028 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t028_ok : covered t028 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t028_0 t028_619) (join (m:=619) (n:=620) t028_1239 t028_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t028_2478 t028_3097) (join (m:=619) (n:=620) t028_3717 t028_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t028_4956 t028_5575) (join (m:=619) (n:=620) t028_6195 t028_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t028_7434 t028_8053) (join (m:=619) (n:=620) t028_8673 t028_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t028_9912 t028_10531) (join (m:=619) (n:=620) t028_11151 t028_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t028_12390 t028_13009) (join (m:=619) (n:=620) t028_13629 t028_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t028_14868 t028_15487) (join (m:=619) (n:=620) t028_16107 t028_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t028_17346 t028_17965) (join (m:=620) (n:=620) t028_18585 t028_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t029 : Box := ⟨7,3,5792,
  [ test 5792 13 8 0x435,
    test 5792 433 254 0x44422f02d0414010c216e29609621540a88071022c022a6038250e401023c1aa30291a368c28da89097200d90f207522c9422aaac111,
    test 5792 433 179 0x11905541d69009d50619cee000c060e0ec484081441c828006bca1cc612012480546828d5945382917224017838c804480a801d4af204,
    test 5792 421 29 0x178091a52200c990190a0b013009c64e2a00082d6061424301126a18169684002f5010a2d88880522862c13a53c830e08d548814c,
    test 5792 181 162 0x14592842206c5d8d0435950824011001f4402061221830,
    test 5792 157 129 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 5792 157 28 0x13089c44a80812411f517088e11448211a43c684,
    test 5792 109 76 0x142bae5e8128aa4240524201c21,
    test 5792 109 33 0x740f790a40c00043050a3446cd2,
    test 5792 97 75 0x919738c62a8001e048895508,
    test 5792 97 22 0x357209ea4ac2180411812154,
    test 5792 73 46 0x12302011c2306d29711,
    test 5792 73 27 0x1a88a420569c0900e64,
    test 5792 61 50 0x1712867cba5bff1a,
    test 5792 61 11 0x1ada9f114e2c50dc,
    test 5792 37 31 0x1710140e15,
    test 5792 37 6 0x18c4c780c ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_0 : check t029 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_724 : check t029 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_1448 : check t029 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_2172 : check t029 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_2896 : check t029 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_3620 : check t029 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_4344 : check t029 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_5068 : check t029 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_5792 : check t029 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_6516 : check t029 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_7240 : check t029 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_7964 : check t029 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_8688 : check t029 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_9412 : check t029 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_10136 : check t029 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t029_10860 : check t029 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t029_ok : covered t029 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t029_0 t029_724) (join (m:=724) (n:=724) t029_1448 t029_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t029_2896 t029_3620) (join (m:=724) (n:=724) t029_4344 t029_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t029_5792 t029_6516) (join (m:=724) (n:=724) t029_7240 t029_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t029_8688 t029_9412) (join (m:=724) (n:=725) t029_10136 t029_10860))))

end GBStrip
