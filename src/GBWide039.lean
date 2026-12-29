import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell039 : Entry := ⟨19,2,1,
  [ spread 9912 37 6 0x53166149,
    spread 9912 37 31 0x52b1b54,
    spread 9912 61 11 0x32df48be7c3b420,
    spread 9912 61 50 0x1134020209c1a009,
    spread 9912 73 27 0x1a087b10842af088c80,
    spread 9912 73 46 0x69202852a17501608e,
    spread 9912 97 22 0xb5308320a002593d09280e62,
    spread 9912 97 75 0x193460440085c0e02512233d3,
    spread 9912 109 33 0x2718064ced02c55330200a20b88,
    spread 9912 109 76 0xda0d400453e015762284008063e,
    spread 9912 157 28 0x8624a664754605b8480e1040c44393306a60c0,
    spread 9912 157 129 0x1980951ac653b91c84400a2cb5c1001422084864,
    spread 9912 241 177 0x8450341525527424220ca0031849108004101222a003590000800a403a4,
    spread 9912 421 29 0xc0c112e60081387121e87499810e0ce2135008ad06f0c0889416222019ba8c812f853955d2814007005440245a448299c00890060,
    spread 9912 421 392 0x6c485252a3020025226a267065119a830c2027da881401293a1c09b2a5429f1229d1f321c2d468211205f1301b001639c01002ca5,
    spread 9912 313 288 0x51648705205080d8c9829438c0c28f047a011805c14b309010e2809d84020a63b40e6107665011,
    spread 9912 241 64 0x5324e65e4c8eb6b4215f3302201902133318911f50d6659e824c29009120 ], []⟩

private theorem cell039_rules : rulesOK 9912 cell039 := by decide +kernel
private theorem cell039_0 : piece 9912 cell039 0 619 := by decide +kernel
private theorem cell039_619 : piece 9912 cell039 619 620 := by decide +kernel
private theorem cell039_1239 : piece 9912 cell039 1239 619 := by decide +kernel
private theorem cell039_1858 : piece 9912 cell039 1858 620 := by decide +kernel
private theorem cell039_2478 : piece 9912 cell039 2478 619 := by decide +kernel
private theorem cell039_3097 : piece 9912 cell039 3097 620 := by decide +kernel
private theorem cell039_3717 : piece 9912 cell039 3717 619 := by decide +kernel
private theorem cell039_4336 : piece 9912 cell039 4336 620 := by decide +kernel
private theorem cell039_4956 : piece 9912 cell039 4956 619 := by decide +kernel
private theorem cell039_5575 : piece 9912 cell039 5575 620 := by decide +kernel
private theorem cell039_6195 : piece 9912 cell039 6195 619 := by decide +kernel
private theorem cell039_6814 : piece 9912 cell039 6814 620 := by decide +kernel
private theorem cell039_7434 : piece 9912 cell039 7434 619 := by decide +kernel
private theorem cell039_8053 : piece 9912 cell039 8053 620 := by decide +kernel
private theorem cell039_8673 : piece 9912 cell039 8673 619 := by decide +kernel
private theorem cell039_9292 : piece 9912 cell039 9292 620 := by decide +kernel
private theorem cell039_9912 : piece 9912 cell039 9912 619 := by decide +kernel
private theorem cell039_10531 : piece 9912 cell039 10531 620 := by decide +kernel
private theorem cell039_11151 : piece 9912 cell039 11151 619 := by decide +kernel
private theorem cell039_11770 : piece 9912 cell039 11770 620 := by decide +kernel
private theorem cell039_12390 : piece 9912 cell039 12390 619 := by decide +kernel
private theorem cell039_13009 : piece 9912 cell039 13009 620 := by decide +kernel
private theorem cell039_13629 : piece 9912 cell039 13629 619 := by decide +kernel
private theorem cell039_14248 : piece 9912 cell039 14248 620 := by decide +kernel
private theorem cell039_14868 : piece 9912 cell039 14868 619 := by decide +kernel
private theorem cell039_15487 : piece 9912 cell039 15487 620 := by decide +kernel
private theorem cell039_16107 : piece 9912 cell039 16107 619 := by decide +kernel
private theorem cell039_16726 : piece 9912 cell039 16726 620 := by decide +kernel
private theorem cell039_17346 : piece 9912 cell039 17346 619 := by decide +kernel
private theorem cell039_17965 : piece 9912 cell039 17965 620 := by decide +kernel
private theorem cell039_18585 : piece 9912 cell039 18585 620 := by decide +kernel
private theorem cell039_19205 : piece 9912 cell039 19205 620 := by decide +kernel

theorem cell039_ok : checked radius cell039 = true :=
  boxOK (R:=9912) (by decide +kernel) cell039_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell039_0 cell039_619) (joinPiece (m:=619) (n:=620) cell039_1239 cell039_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell039_2478 cell039_3097) (joinPiece (m:=619) (n:=620) cell039_3717 cell039_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell039_4956 cell039_5575) (joinPiece (m:=619) (n:=620) cell039_6195 cell039_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell039_7434 cell039_8053) (joinPiece (m:=619) (n:=620) cell039_8673 cell039_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell039_9912 cell039_10531) (joinPiece (m:=619) (n:=620) cell039_11151 cell039_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell039_12390 cell039_13009) (joinPiece (m:=619) (n:=620) cell039_13629 cell039_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell039_14868 cell039_15487) (joinPiece (m:=619) (n:=620) cell039_16107 cell039_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell039_17346 cell039_17965) (joinPiece (m:=620) (n:=620) cell039_18585 cell039_19205)))))

#print axioms cell039_ok

def cell040 : Entry := ⟨19,2,2,
  [ spread 5792 37 6 0x2804dc3a1,
    spread 5792 37 31 0x440632c2b,
    spread 5792 61 11 0xc42081400384253,
    spread 5792 61 50 0x970e154000921,
    spread 5792 73 27 0x4a6678850145f00023,
    spread 5792 73 46 0x93e70032a2380204c9,
    spread 5792 97 22 0x7a0212b143a13028ec12107,
    spread 5792 97 75 0x1b080a182a884b101286c988d,
    spread 5792 109 33 0x4201248801cdc11540e24516979,
    spread 5792 109 76 0x18f8f2324103a500401984844551,
    spread 5792 157 28 0x20168540d52e1145d041114e29914728d006a1,
    spread 5792 157 129 0x702d83d0d04b001870604b2107000882c39b781,
    spread 5792 181 19 0xa10f04288411041170022580c800094188900203034a9,
    spread 5792 421 29 0x93c21f82402a70035429cd03cd144484e59e028843a81184e1b48109007eec5a12007a8ccc83a804403274021e502c1a800a8c1cb,
    spread 5792 193 81 0x66cc10b62135a5c03847290640c1b4408a0141120070312d ], [⟨5792,5792,0,0⟩,⟨3312,8272,0,1240⟩]⟩

private theorem cell040_rules : rulesOK 5792 cell040 := by decide +kernel
private theorem cell040_0 : piece 5792 cell040 0 724 := by decide +kernel
private theorem cell040_724 : piece 5792 cell040 724 724 := by decide +kernel
private theorem cell040_1448 : piece 5792 cell040 1448 724 := by decide +kernel
private theorem cell040_2172 : piece 5792 cell040 2172 724 := by decide +kernel
private theorem cell040_2896 : piece 5792 cell040 2896 724 := by decide +kernel
private theorem cell040_3620 : piece 5792 cell040 3620 724 := by decide +kernel
private theorem cell040_4344 : piece 5792 cell040 4344 724 := by decide +kernel
private theorem cell040_5068 : piece 5792 cell040 5068 724 := by decide +kernel
private theorem cell040_5792 : piece 5792 cell040 5792 724 := by decide +kernel
private theorem cell040_6516 : piece 5792 cell040 6516 724 := by decide +kernel
private theorem cell040_7240 : piece 5792 cell040 7240 724 := by decide +kernel
private theorem cell040_7964 : piece 5792 cell040 7964 724 := by decide +kernel
private theorem cell040_8688 : piece 5792 cell040 8688 724 := by decide +kernel
private theorem cell040_9412 : piece 5792 cell040 9412 724 := by decide +kernel
private theorem cell040_10136 : piece 5792 cell040 10136 724 := by decide +kernel
private theorem cell040_10860 : piece 5792 cell040 10860 725 := by decide +kernel

theorem cell040_ok : checked radius cell040 = true :=
  boxOK (R:=5792) (by decide +kernel) cell040_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell040_0 cell040_724) (joinPiece (m:=724) (n:=724) cell040_1448 cell040_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell040_2896 cell040_3620) (joinPiece (m:=724) (n:=724) cell040_4344 cell040_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell040_5792 cell040_6516) (joinPiece (m:=724) (n:=724) cell040_7240 cell040_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell040_8688 cell040_9412) (joinPiece (m:=724) (n:=725) cell040_10136 cell040_10860))))

#print axioms cell040_ok

def cell041 : Entry := ⟨19,3,0,
  [ spread 9912 37 6 0x3b6046a4,
    spread 9912 37 31 0x3b6046a4,
    spread 9912 61 11 0x2adf58be78614a5,
    spread 9912 61 50 0x2adf58be78614a5,
    spread 9912 73 27 0x704a464f4408a31409,
    spread 9912 73 46 0x704a464f4408a31409,
    spread 9912 97 22 0x1f200491003029519461b0acc,
    spread 9912 97 75 0x1f200491003029519461b0acc,
    spread 9912 109 33 0x1080420ccc008299cba90664da18,
    spread 9912 109 76 0x1080420ccc008299cba90664da18,
    spread 9912 157 28 0x152190340043d622f2e040c0e34004aa902caa60,
    spread 9912 157 129 0x152190340043d622f2e040c0e34004aa902caa60,
    spread 9912 241 64 0xc40432aaa00250088004c0b0680048349ca708c201099e003fa2020a0a52,
    spread 9912 193 112 0x1400ee0800aae454700445a23e1153430008d208067745c9,
    spread 9912 349 213 0xa80063002244500040e0e0300925d31585e848519943625504a1e44014620cc70760362688d468238540b72,
    spread 9912 241 177 0xc40432aaa00250088004c0b0680048349ca708c201099e003fa2020a0a52,
    spread 9912 337 148 0x414c040100884674adc85818109340e464c10d490c044448869905510ad29b42164a43c2741027f2402a ], []⟩

private theorem cell041_rules : rulesOK 9912 cell041 := by decide +kernel
private theorem cell041_0 : piece 9912 cell041 0 619 := by decide +kernel
private theorem cell041_619 : piece 9912 cell041 619 620 := by decide +kernel
private theorem cell041_1239 : piece 9912 cell041 1239 619 := by decide +kernel
private theorem cell041_1858 : piece 9912 cell041 1858 620 := by decide +kernel
private theorem cell041_2478 : piece 9912 cell041 2478 619 := by decide +kernel
private theorem cell041_3097 : piece 9912 cell041 3097 620 := by decide +kernel
private theorem cell041_3717 : piece 9912 cell041 3717 619 := by decide +kernel
private theorem cell041_4336 : piece 9912 cell041 4336 620 := by decide +kernel
private theorem cell041_4956 : piece 9912 cell041 4956 619 := by decide +kernel
private theorem cell041_5575 : piece 9912 cell041 5575 620 := by decide +kernel
private theorem cell041_6195 : piece 9912 cell041 6195 619 := by decide +kernel
private theorem cell041_6814 : piece 9912 cell041 6814 620 := by decide +kernel
private theorem cell041_7434 : piece 9912 cell041 7434 619 := by decide +kernel
private theorem cell041_8053 : piece 9912 cell041 8053 620 := by decide +kernel
private theorem cell041_8673 : piece 9912 cell041 8673 619 := by decide +kernel
private theorem cell041_9292 : piece 9912 cell041 9292 620 := by decide +kernel
private theorem cell041_9912 : piece 9912 cell041 9912 619 := by decide +kernel
private theorem cell041_10531 : piece 9912 cell041 10531 620 := by decide +kernel
private theorem cell041_11151 : piece 9912 cell041 11151 619 := by decide +kernel
private theorem cell041_11770 : piece 9912 cell041 11770 620 := by decide +kernel
private theorem cell041_12390 : piece 9912 cell041 12390 619 := by decide +kernel
private theorem cell041_13009 : piece 9912 cell041 13009 620 := by decide +kernel
private theorem cell041_13629 : piece 9912 cell041 13629 619 := by decide +kernel
private theorem cell041_14248 : piece 9912 cell041 14248 620 := by decide +kernel
private theorem cell041_14868 : piece 9912 cell041 14868 619 := by decide +kernel
private theorem cell041_15487 : piece 9912 cell041 15487 620 := by decide +kernel
private theorem cell041_16107 : piece 9912 cell041 16107 619 := by decide +kernel
private theorem cell041_16726 : piece 9912 cell041 16726 620 := by decide +kernel
private theorem cell041_17346 : piece 9912 cell041 17346 619 := by decide +kernel
private theorem cell041_17965 : piece 9912 cell041 17965 620 := by decide +kernel
private theorem cell041_18585 : piece 9912 cell041 18585 620 := by decide +kernel
private theorem cell041_19205 : piece 9912 cell041 19205 620 := by decide +kernel

theorem cell041_ok : checked radius cell041 = true :=
  boxOK (R:=9912) (by decide +kernel) cell041_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell041_0 cell041_619) (joinPiece (m:=619) (n:=620) cell041_1239 cell041_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell041_2478 cell041_3097) (joinPiece (m:=619) (n:=620) cell041_3717 cell041_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell041_4956 cell041_5575) (joinPiece (m:=619) (n:=620) cell041_6195 cell041_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell041_7434 cell041_8053) (joinPiece (m:=619) (n:=620) cell041_8673 cell041_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell041_9912 cell041_10531) (joinPiece (m:=619) (n:=620) cell041_11151 cell041_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell041_12390 cell041_13009) (joinPiece (m:=619) (n:=620) cell041_13629 cell041_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell041_14868 cell041_15487) (joinPiece (m:=619) (n:=620) cell041_16107 cell041_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell041_17346 cell041_17965) (joinPiece (m:=620) (n:=620) cell041_18585 cell041_19205)))))

#print axioms cell041_ok

end GBCrowdBits.Wide
