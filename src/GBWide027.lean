import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell027 : Entry := ⟨17,7,1,
  [ spread 5792 37 6 0x4d81019f0,
    spread 5792 37 31 0x24b049887,
    spread 5792 61 11 0x18740a0209a00048,
    spread 5792 61 50 0x22c940347801000,
    spread 5792 73 27 0x826811103997ac440c,
    spread 5792 73 46 0xa0764c40e4214902f0,
    spread 5792 97 22 0x101d90d0c90560d1094c07214,
    spread 5792 97 75 0x42aa44481e0005518c73a624,
    spread 5792 109 33 0x16143235c3266200ab0381411182,
    spread 5792 109 76 0x901e16125027445a90528cc8144,
    spread 5792 157 28 0xf43000ba5a30b4406c05858a80610d185154304,
    spread 5792 157 129 0xa9c220180619430cba2005b114e4d7078608140,
    spread 5792 241 64 0x10018101481380045da20054087232000c428b0218681402d059356da104c,
    spread 5792 337 148 0x1014a0929414b233c201c0d3b1059c050914801230445820c443034a911462d30400d97a19e9f829910,
    spread 5792 313 288 0x31148260906a808818228227b58c000fc031aa83c03496081046246ca08480b85ba2a4419709f0 ], []⟩

private theorem cell027_rules : rulesOK 5792 cell027 := by decide +kernel
private theorem cell027_0 : piece 5792 cell027 0 724 := by decide +kernel
private theorem cell027_724 : piece 5792 cell027 724 724 := by decide +kernel
private theorem cell027_1448 : piece 5792 cell027 1448 724 := by decide +kernel
private theorem cell027_2172 : piece 5792 cell027 2172 724 := by decide +kernel
private theorem cell027_2896 : piece 5792 cell027 2896 724 := by decide +kernel
private theorem cell027_3620 : piece 5792 cell027 3620 724 := by decide +kernel
private theorem cell027_4344 : piece 5792 cell027 4344 724 := by decide +kernel
private theorem cell027_5068 : piece 5792 cell027 5068 724 := by decide +kernel
private theorem cell027_5792 : piece 5792 cell027 5792 724 := by decide +kernel
private theorem cell027_6516 : piece 5792 cell027 6516 724 := by decide +kernel
private theorem cell027_7240 : piece 5792 cell027 7240 724 := by decide +kernel
private theorem cell027_7964 : piece 5792 cell027 7964 724 := by decide +kernel
private theorem cell027_8688 : piece 5792 cell027 8688 724 := by decide +kernel
private theorem cell027_9412 : piece 5792 cell027 9412 724 := by decide +kernel
private theorem cell027_10136 : piece 5792 cell027 10136 724 := by decide +kernel
private theorem cell027_10860 : piece 5792 cell027 10860 725 := by decide +kernel

theorem cell027_ok : checked radius cell027 = true :=
  boxOK (R:=5792) (by decide +kernel) cell027_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell027_0 cell027_724) (joinPiece (m:=724) (n:=724) cell027_1448 cell027_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell027_2896 cell027_3620) (joinPiece (m:=724) (n:=724) cell027_4344 cell027_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell027_5792 cell027_6516) (joinPiece (m:=724) (n:=724) cell027_7240 cell027_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell027_8688 cell027_9412) (joinPiece (m:=724) (n:=725) cell027_10136 cell027_10860))))

#print axioms cell027_ok

def cell028 : Entry := ⟨17,7,2,
  [ spread 9912 37 6 0x1200a0ead8,
    spread 9912 37 31 0xc2024559a,
    spread 9912 61 11 0xec28d1ca23e56d6,
    spread 9912 61 50 0x111002601841a908,
    spread 9912 73 27 0x59864ab08331213a,
    spread 9912 73 46 0x1c8a990c2611a90b20,
    spread 9912 97 22 0x193460440085c0e02512233d3,
    spread 9912 97 75 0x15e84810004683801720fd690,
    spread 9912 109 33 0x4c0205353010c537cd40244a648,
    spread 9912 109 76 0x82282da0243380c956750284740,
    spread 9912 157 28 0x8a48738552065058a80e0e65783b040c20102c,
    spread 9912 157 129 0x6904273360f2021794942082a082580425c02f1,
    spread 9912 421 29 0x82a8a06f1805c78b3050765446d01805cd40000a043882103c1801c89b808002028161e4038890d23c32a6400228e60c6441f1044,
    spread 9912 373 269 0xf40a4a22c91dde800302016a0410899440084a3109838602726d008c62901f89a2848ea41e12020421d2bc0802e9a,
    spread 9912 13 5 0xf8,
    spread 9912 397 63 0x35027920da0f18fe10bd246435c8816046008c00690101d23290c82240a0e02101324430416e9310a4e47425422895098c0,
    spread 9912 349 136 0x6031700c4031206420a927e148110fa206c892e9e38101b61101304738682ac4c00e9647804551401312110 ], []⟩

private theorem cell028_rules : rulesOK 9912 cell028 := by decide +kernel
private theorem cell028_0 : piece 9912 cell028 0 619 := by decide +kernel
private theorem cell028_619 : piece 9912 cell028 619 620 := by decide +kernel
private theorem cell028_1239 : piece 9912 cell028 1239 619 := by decide +kernel
private theorem cell028_1858 : piece 9912 cell028 1858 620 := by decide +kernel
private theorem cell028_2478 : piece 9912 cell028 2478 619 := by decide +kernel
private theorem cell028_3097 : piece 9912 cell028 3097 620 := by decide +kernel
private theorem cell028_3717 : piece 9912 cell028 3717 619 := by decide +kernel
private theorem cell028_4336 : piece 9912 cell028 4336 620 := by decide +kernel
private theorem cell028_4956 : piece 9912 cell028 4956 619 := by decide +kernel
private theorem cell028_5575 : piece 9912 cell028 5575 620 := by decide +kernel
private theorem cell028_6195 : piece 9912 cell028 6195 619 := by decide +kernel
private theorem cell028_6814 : piece 9912 cell028 6814 620 := by decide +kernel
private theorem cell028_7434 : piece 9912 cell028 7434 619 := by decide +kernel
private theorem cell028_8053 : piece 9912 cell028 8053 620 := by decide +kernel
private theorem cell028_8673 : piece 9912 cell028 8673 619 := by decide +kernel
private theorem cell028_9292 : piece 9912 cell028 9292 620 := by decide +kernel
private theorem cell028_9912 : piece 9912 cell028 9912 619 := by decide +kernel
private theorem cell028_10531 : piece 9912 cell028 10531 620 := by decide +kernel
private theorem cell028_11151 : piece 9912 cell028 11151 619 := by decide +kernel
private theorem cell028_11770 : piece 9912 cell028 11770 620 := by decide +kernel
private theorem cell028_12390 : piece 9912 cell028 12390 619 := by decide +kernel
private theorem cell028_13009 : piece 9912 cell028 13009 620 := by decide +kernel
private theorem cell028_13629 : piece 9912 cell028 13629 619 := by decide +kernel
private theorem cell028_14248 : piece 9912 cell028 14248 620 := by decide +kernel
private theorem cell028_14868 : piece 9912 cell028 14868 619 := by decide +kernel
private theorem cell028_15487 : piece 9912 cell028 15487 620 := by decide +kernel
private theorem cell028_16107 : piece 9912 cell028 16107 619 := by decide +kernel
private theorem cell028_16726 : piece 9912 cell028 16726 620 := by decide +kernel
private theorem cell028_17346 : piece 9912 cell028 17346 619 := by decide +kernel
private theorem cell028_17965 : piece 9912 cell028 17965 620 := by decide +kernel
private theorem cell028_18585 : piece 9912 cell028 18585 620 := by decide +kernel
private theorem cell028_19205 : piece 9912 cell028 19205 620 := by decide +kernel

theorem cell028_ok : checked radius cell028 = true :=
  boxOK (R:=9912) (by decide +kernel) cell028_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell028_0 cell028_619) (joinPiece (m:=619) (n:=620) cell028_1239 cell028_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell028_2478 cell028_3097) (joinPiece (m:=619) (n:=620) cell028_3717 cell028_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell028_4956 cell028_5575) (joinPiece (m:=619) (n:=620) cell028_6195 cell028_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell028_7434 cell028_8053) (joinPiece (m:=619) (n:=620) cell028_8673 cell028_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell028_9912 cell028_10531) (joinPiece (m:=619) (n:=620) cell028_11151 cell028_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell028_12390 cell028_13009) (joinPiece (m:=619) (n:=620) cell028_13629 cell028_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell028_14868 cell028_15487) (joinPiece (m:=619) (n:=620) cell028_16107 cell028_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell028_17346 cell028_17965) (joinPiece (m:=620) (n:=620) cell028_18585 cell028_19205)))))

#print axioms cell028_ok

def cell029 : Entry := ⟨17,7,3,
  [ spread 5792 37 6 0x3b6046a4,
    spread 5792 37 31 0x150d318089,
    spread 5792 61 11 0x18d81b09ec2604cc,
    spread 5792 61 50 0x94978814461a060,
    spread 5792 73 27 0x1c823002a0256786524,
    spread 5792 73 46 0x12302011c2306d29711,
    spread 5792 97 22 0x1336c8205ce91138c11220030,
    spread 5792 97 75 0xa205a38e860007990d486304,
    spread 5792 109 33 0x80c781e669c42e8101114867002,
    spread 5792 109 76 0x1b075042820e602b59c215180025,
    spread 5792 157 28 0x4c5096b08853342f0a0b4807514410362806c08,
    spread 5792 157 129 0x3020226134624c0019a6b4214171292380de01e,
    spread 5792 421 392 0x13c817401a0403484808609883ac7c120201431180a2422f281911002062a93e00214941009c9157064004242871c1906a940a1d49,
    spread 5792 277 60 0x8489401983e768143a4424884c90cc9081502039b61e10e60801d2205f42bc8404804,
    spread 5792 397 63 0x4b8010a09440a26c39a50162066a62c4624aa340c6402318f2871d703d0033082200002a3046586b39c28a2108222656b0,
    spread 5792 193 81 0x20cc70c64f09e9e148b40780020c83059714843111884140 ], []⟩

private theorem cell029_rules : rulesOK 5792 cell029 := by decide +kernel
private theorem cell029_0 : piece 5792 cell029 0 724 := by decide +kernel
private theorem cell029_724 : piece 5792 cell029 724 724 := by decide +kernel
private theorem cell029_1448 : piece 5792 cell029 1448 724 := by decide +kernel
private theorem cell029_2172 : piece 5792 cell029 2172 724 := by decide +kernel
private theorem cell029_2896 : piece 5792 cell029 2896 724 := by decide +kernel
private theorem cell029_3620 : piece 5792 cell029 3620 724 := by decide +kernel
private theorem cell029_4344 : piece 5792 cell029 4344 724 := by decide +kernel
private theorem cell029_5068 : piece 5792 cell029 5068 724 := by decide +kernel
private theorem cell029_5792 : piece 5792 cell029 5792 724 := by decide +kernel
private theorem cell029_6516 : piece 5792 cell029 6516 724 := by decide +kernel
private theorem cell029_7240 : piece 5792 cell029 7240 724 := by decide +kernel
private theorem cell029_7964 : piece 5792 cell029 7964 724 := by decide +kernel
private theorem cell029_8688 : piece 5792 cell029 8688 724 := by decide +kernel
private theorem cell029_9412 : piece 5792 cell029 9412 724 := by decide +kernel
private theorem cell029_10136 : piece 5792 cell029 10136 724 := by decide +kernel
private theorem cell029_10860 : piece 5792 cell029 10860 725 := by decide +kernel

theorem cell029_ok : checked radius cell029 = true :=
  boxOK (R:=5792) (by decide +kernel) cell029_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell029_0 cell029_724) (joinPiece (m:=724) (n:=724) cell029_1448 cell029_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell029_2896 cell029_3620) (joinPiece (m:=724) (n:=724) cell029_4344 cell029_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell029_5792 cell029_6516) (joinPiece (m:=724) (n:=724) cell029_7240 cell029_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell029_8688 cell029_9412) (joinPiece (m:=724) (n:=725) cell029_10136 cell029_10860))))

#print axioms cell029_ok

end GBCrowdBits.Wide
