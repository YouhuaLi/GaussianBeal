import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t063 : Box := ⟨10,10,5792,
  [ test 5792 13 5 0xb09,
    test 5792 181 162 0x1e2881db021a6204255b8825080f9580a15f045010bc7,
    test 5792 193 81 0x1a25aa409bc323079020e0a906720c081053b881100aa3022,
    test 5792 157 129 0x140625bc180c6b02635230d40010999c50a7208,
    test 5792 157 28 0x460621c224c825691384416a68c144802e2032e,
    test 5792 109 76 0x4c0205353010c537cd40244a648,
    test 5792 109 33 0x6d4b82c1186e82824901120c1e,
    test 5792 97 75 0x4a01a06671cd4a5822018a90,
    test 5792 97 22 0x4b620312fb816482a1054050,
    test 5792 73 46 0x1462269985b30b0802,
    test 5792 73 27 0x1d24201614dc340a64,
    test 5792 61 50 0x3609000084030,
    test 5792 61 11 0x88110144040084,
    test 5792 37 31 0x244b2d424,
    test 5792 37 6 0x95881b700 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_0 : check t063 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_724 : check t063 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_1448 : check t063 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_2172 : check t063 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_2896 : check t063 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_3620 : check t063 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_4344 : check t063 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_5068 : check t063 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_5792 : check t063 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_6516 : check t063 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_7240 : check t063 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_7964 : check t063 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_8688 : check t063 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_9412 : check t063 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_10136 : check t063 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t063_10860 : check t063 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t063_ok : covered t063 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t063_0 t063_724) (join (m:=724) (n:=724) t063_1448 t063_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t063_2896 t063_3620) (join (m:=724) (n:=724) t063_4344 t063_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t063_5792 t063_6516) (join (m:=724) (n:=724) t063_7240 t063_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t063_8688 t063_9412) (join (m:=724) (n:=725) t063_10136 t063_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t064 : Box := ⟨11,0,9912,
  [ test 9912 277 60 0x21080d802d960c1002057db444088825492b8ab34852c198212816301142e918e51c,
    test 9912 373 104 0x12505561304e007d88011a933080a1a6108e6196ca08269550b7b5611d00a21822a106144ae002020002214714ccc2,
    test 9912 421 392 0x56b000262a434021911a1c822001800620404225002201084501182814c004947b7c2291d102fc83052611601104b0090211a40f8,
    test 9912 421 29 0x56b000262a434021911a1c822001800620404225002201084501182814c004947b7c2291d102fc83052611601104b0090211a40f8,
    test 9912 157 129 0x4139428e6642000ac312b190358c060f69180a0,
    test 9912 157 28 0x4139428e6642000ac312b190358c060f69180a0,
    test 9912 109 76 0x1182c1400bad88834541a036094a,
    test 9912 109 33 0x1182c1400bad88834541a036094a,
    test 9912 97 75 0x1548b209210d380a9005a1968,
    test 9912 97 22 0x1548b209210d380a9005a1968,
    test 9912 73 46 0x10e220113643a25d090,
    test 9912 73 27 0x10e220113643a25d090,
    test 9912 61 50 0x360f010084931,
    test 9912 61 11 0x360f010084931,
    test 9912 37 31 0xa1c0a023b,
    test 9912 37 6 0xa1c0a023b ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_0 : check t064 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_619 : check t064 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_1239 : check t064 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_1858 : check t064 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_2478 : check t064 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_3097 : check t064 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_3717 : check t064 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_4336 : check t064 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_4956 : check t064 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_5575 : check t064 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_6195 : check t064 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_6814 : check t064 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_7434 : check t064 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_8053 : check t064 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_8673 : check t064 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_9292 : check t064 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_9912 : check t064 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_10531 : check t064 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_11151 : check t064 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_11770 : check t064 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_12390 : check t064 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_13009 : check t064 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_13629 : check t064 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_14248 : check t064 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_14868 : check t064 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_15487 : check t064 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_16107 : check t064 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_16726 : check t064 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_17346 : check t064 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_17965 : check t064 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_18585 : check t064 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t064_19205 : check t064 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t064_ok : covered t064 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t064_0 t064_619) (join (m:=619) (n:=620) t064_1239 t064_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t064_2478 t064_3097) (join (m:=619) (n:=620) t064_3717 t064_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t064_4956 t064_5575) (join (m:=619) (n:=620) t064_6195 t064_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t064_7434 t064_8053) (join (m:=619) (n:=620) t064_8673 t064_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t064_9912 t064_10531) (join (m:=619) (n:=620) t064_11151 t064_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t064_12390 t064_13009) (join (m:=619) (n:=620) t064_13629 t064_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t064_14868 t064_15487) (join (m:=619) (n:=620) t064_16107 t064_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t064_17346 t064_17965) (join (m:=620) (n:=620) t064_18585 t064_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t065 : Box := ⟨11,1,5792,
  [ test 5792 397 334 0x1c5c4488c18349e83d28c0001974554120000020d104a1317818094052098daba6b8c45c2202be810d11018469e38004d424,
    test 5792 421 392 0x1401200012ad46cc4983389856d32a22306880653504865305a008594800008329d441da104c0228a20303340497b86629501180a,
    test 5792 181 19 0xd0940010886400a91965e7001040c8282222a805a4811,
    test 5792 157 129 0x140625bc180c6b02635230d40010999c50a7208,
    test 5792 157 28 0x110802e2711212a2820126900a85296213215be3,
    test 5792 109 76 0x4c01f54806291d0981301b90618,
    test 5792 109 33 0x41842c4508709287e085c451524,
    test 5792 97 75 0x5a61680254072c21241344aa,
    test 5792 97 22 0x92023758513a4086f0604803,
    test 5792 73 46 0xbaa663a408c103182,
    test 5792 73 27 0x1100f1991222290681e,
    test 5792 61 50 0x1434026619900b0b,
    test 5792 61 11 0x3609000084030,
    test 5792 37 31 0x1a31429908,
    test 5792 37 6 0x1200a0ead8 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_0 : check t065 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_724 : check t065 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_1448 : check t065 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_2172 : check t065 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_2896 : check t065 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_3620 : check t065 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_4344 : check t065 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_5068 : check t065 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_5792 : check t065 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_6516 : check t065 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_7240 : check t065 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_7964 : check t065 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_8688 : check t065 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_9412 : check t065 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_10136 : check t065 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t065_10860 : check t065 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t065_ok : covered t065 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t065_0 t065_724) (join (m:=724) (n:=724) t065_1448 t065_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t065_2896 t065_3620) (join (m:=724) (n:=724) t065_4344 t065_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t065_5792 t065_6516) (join (m:=724) (n:=724) t065_7240 t065_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t065_8688 t065_9412) (join (m:=724) (n:=725) t065_10136 t065_10860))))

end GBStrip
