import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell009 : Entry := ⟨17,4,1,
  [ spread 9912 37 6 0x1710140e15,
    spread 9912 37 31 0x90ad34890,
    spread 9912 61 11 0x425608601900222,
    spread 9912 61 50 0x1712867cba5bff1a,
    spread 9912 73 27 0xc211e4809112ce3230,
    spread 9912 73 46 0x2104d0451da950451c,
    spread 9912 97 22 0x420c220916222b2c25a69584,
    spread 9912 97 75 0x50302eb064827a85010914f,
    spread 9912 109 33 0x9435045c4610296969051460162,
    spread 9912 109 76 0x6182760320642e251804abe00c8,
    spread 9912 157 28 0x3b6a04c100a5cc2482212552521144916c92043,
    spread 9912 157 129 0x15d6074562409b05280c800234025940c064ba92,
    spread 9912 241 64 0x1a5ccf001681041719d0da8022828b004a0b10023c24551a800c08446290,
    spread 9912 397 63 0x549cae5860c4f6902a90898154221c0c00202d61291114e44941824846e5d217264e2d40003955c003c0209c84082238500,
    spread 9912 457 109 0x111538810b8c8d2c424c13922b5a800084c30200612010c8a40a0b71508414c182051691da34250ec7481f4818c906924e01080330652c2ba5,
    spread 9912 193 81 0x62ca0204600ac54041120c42db1519ea33413e4e8240930,
    spread 9912 13 5 0x7c0 ], []⟩

private theorem cell009_rules : rulesOK 9912 cell009 := by decide +kernel
private theorem cell009_0 : piece 9912 cell009 0 619 := by decide +kernel
private theorem cell009_619 : piece 9912 cell009 619 620 := by decide +kernel
private theorem cell009_1239 : piece 9912 cell009 1239 619 := by decide +kernel
private theorem cell009_1858 : piece 9912 cell009 1858 620 := by decide +kernel
private theorem cell009_2478 : piece 9912 cell009 2478 619 := by decide +kernel
private theorem cell009_3097 : piece 9912 cell009 3097 620 := by decide +kernel
private theorem cell009_3717 : piece 9912 cell009 3717 619 := by decide +kernel
private theorem cell009_4336 : piece 9912 cell009 4336 620 := by decide +kernel
private theorem cell009_4956 : piece 9912 cell009 4956 619 := by decide +kernel
private theorem cell009_5575 : piece 9912 cell009 5575 620 := by decide +kernel
private theorem cell009_6195 : piece 9912 cell009 6195 619 := by decide +kernel
private theorem cell009_6814 : piece 9912 cell009 6814 620 := by decide +kernel
private theorem cell009_7434 : piece 9912 cell009 7434 619 := by decide +kernel
private theorem cell009_8053 : piece 9912 cell009 8053 620 := by decide +kernel
private theorem cell009_8673 : piece 9912 cell009 8673 619 := by decide +kernel
private theorem cell009_9292 : piece 9912 cell009 9292 620 := by decide +kernel
private theorem cell009_9912 : piece 9912 cell009 9912 619 := by decide +kernel
private theorem cell009_10531 : piece 9912 cell009 10531 620 := by decide +kernel
private theorem cell009_11151 : piece 9912 cell009 11151 619 := by decide +kernel
private theorem cell009_11770 : piece 9912 cell009 11770 620 := by decide +kernel
private theorem cell009_12390 : piece 9912 cell009 12390 619 := by decide +kernel
private theorem cell009_13009 : piece 9912 cell009 13009 620 := by decide +kernel
private theorem cell009_13629 : piece 9912 cell009 13629 619 := by decide +kernel
private theorem cell009_14248 : piece 9912 cell009 14248 620 := by decide +kernel
private theorem cell009_14868 : piece 9912 cell009 14868 619 := by decide +kernel
private theorem cell009_15487 : piece 9912 cell009 15487 620 := by decide +kernel
private theorem cell009_16107 : piece 9912 cell009 16107 619 := by decide +kernel
private theorem cell009_16726 : piece 9912 cell009 16726 620 := by decide +kernel
private theorem cell009_17346 : piece 9912 cell009 17346 619 := by decide +kernel
private theorem cell009_17965 : piece 9912 cell009 17965 620 := by decide +kernel
private theorem cell009_18585 : piece 9912 cell009 18585 620 := by decide +kernel
private theorem cell009_19205 : piece 9912 cell009 19205 620 := by decide +kernel

theorem cell009_ok : checked radius cell009 = true :=
  boxOK (R:=9912) (by decide +kernel) cell009_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell009_0 cell009_619) (joinPiece (m:=619) (n:=620) cell009_1239 cell009_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell009_2478 cell009_3097) (joinPiece (m:=619) (n:=620) cell009_3717 cell009_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell009_4956 cell009_5575) (joinPiece (m:=619) (n:=620) cell009_6195 cell009_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell009_7434 cell009_8053) (joinPiece (m:=619) (n:=620) cell009_8673 cell009_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell009_9912 cell009_10531) (joinPiece (m:=619) (n:=620) cell009_11151 cell009_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell009_12390 cell009_13009) (joinPiece (m:=619) (n:=620) cell009_13629 cell009_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell009_14868 cell009_15487) (joinPiece (m:=619) (n:=620) cell009_16107 cell009_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell009_17346 cell009_17965) (joinPiece (m:=620) (n:=620) cell009_18585 cell009_19205)))))

#print axioms cell009_ok

def cell010 : Entry := ⟨17,4,2,
  [ spread 5792 37 6 0x1002d5126a,
    spread 5792 37 31 0x170ec8051,
    spread 5792 61 11 0x1816188a047a4a4,
    spread 5792 61 50 0x480016410140b86,
    spread 5792 73 27 0x929879a9015003104e,
    spread 5792 73 46 0xe2882a56e2882c8210,
    spread 5792 97 22 0xb81022741853a04b82288a0e,
    spread 5792 97 75 0xe0f01481340b28bc68101548,
    spread 5792 109 33 0x1418325e50219154a2619cc070,
    spread 5792 109 76 0x5141ded22ec0525840b42044108,
    spread 5792 157 28 0x7b866b20214417b02a6241440c07810b4040784,
    spread 5792 157 129 0x2292948c300ed010e8ba8860a0e54a622680812,
    spread 5792 241 177 0x25240208c112a2e0c2270003294860770110056e824206810ea061888805,
    spread 5792 181 19 0x885b44493601888bc350500f0013064003310860801,
    spread 5792 457 348 0x114eb3091eab0413fc4c430556c40860ee0884642c0020994b70081e441892441ac3f881589050509a92022d00164012020820eab21560c48,
    spread 5792 13 8 0x1294 ], []⟩

private theorem cell010_rules : rulesOK 5792 cell010 := by decide +kernel
private theorem cell010_0 : piece 5792 cell010 0 724 := by decide +kernel
private theorem cell010_724 : piece 5792 cell010 724 724 := by decide +kernel
private theorem cell010_1448 : piece 5792 cell010 1448 724 := by decide +kernel
private theorem cell010_2172 : piece 5792 cell010 2172 724 := by decide +kernel
private theorem cell010_2896 : piece 5792 cell010 2896 724 := by decide +kernel
private theorem cell010_3620 : piece 5792 cell010 3620 724 := by decide +kernel
private theorem cell010_4344 : piece 5792 cell010 4344 724 := by decide +kernel
private theorem cell010_5068 : piece 5792 cell010 5068 724 := by decide +kernel
private theorem cell010_5792 : piece 5792 cell010 5792 724 := by decide +kernel
private theorem cell010_6516 : piece 5792 cell010 6516 724 := by decide +kernel
private theorem cell010_7240 : piece 5792 cell010 7240 724 := by decide +kernel
private theorem cell010_7964 : piece 5792 cell010 7964 724 := by decide +kernel
private theorem cell010_8688 : piece 5792 cell010 8688 724 := by decide +kernel
private theorem cell010_9412 : piece 5792 cell010 9412 724 := by decide +kernel
private theorem cell010_10136 : piece 5792 cell010 10136 724 := by decide +kernel
private theorem cell010_10860 : piece 5792 cell010 10860 725 := by decide +kernel

theorem cell010_ok : checked radius cell010 = true :=
  boxOK (R:=5792) (by decide +kernel) cell010_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell010_0 cell010_724) (joinPiece (m:=724) (n:=724) cell010_1448 cell010_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell010_2896 cell010_3620) (joinPiece (m:=724) (n:=724) cell010_4344 cell010_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell010_5792 cell010_6516) (joinPiece (m:=724) (n:=724) cell010_7240 cell010_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell010_8688 cell010_9412) (joinPiece (m:=724) (n:=725) cell010_10136 cell010_10860))))

#print axioms cell010_ok

def cell011 : Entry := ⟨17,4,3,
  [ spread 9912 37 6 0x1cc8660244,
    spread 9912 37 31 0x4a19a3281,
    spread 9912 61 11 0x109003601804098d,
    spread 9912 61 50 0x1ada9f114e2c50dc,
    spread 9912 73 27 0x1721233043549866800,
    spread 9912 73 46 0xbaa663a408c103182,
    spread 9912 97 22 0x67b0c4285891b4b405010403,
    spread 9912 97 75 0x280a8215049a077d23011b48,
    spread 9912 109 33 0x1219444ba019a44870d84021b890,
    spread 9912 109 76 0x20002bd0d542c2e5845030e9094,
    spread 9912 157 28 0x200794222606710a52394611f10008885a245f2,
    spread 9912 157 129 0x1e01ec0712523a0a10b5966000c918b219101030,
    spread 9912 241 64 0x960100a1011000546600c0141004200424891250c1095809f160ca200a44,
    spread 9912 229 122 0x480010c0b007190442380b554eeb90450200ee820c0419d6dc7f80101,
    spread 9912 277 60 0x3adcda11083733911500542087d204c8266848b00656100474480112f4c00a0b0e082,
    spread 9912 409 266 0x1ac8e51e95080e88e0854200205164030b806660588a1414650d28a259400fb803d01d414341e013c40a0c50ec429928081470,
    spread 9912 181 19 0x693b01c00d72bd088c020812891011490889200013718 ], []⟩

private theorem cell011_rules : rulesOK 9912 cell011 := by decide +kernel
private theorem cell011_0 : piece 9912 cell011 0 619 := by decide +kernel
private theorem cell011_619 : piece 9912 cell011 619 620 := by decide +kernel
private theorem cell011_1239 : piece 9912 cell011 1239 619 := by decide +kernel
private theorem cell011_1858 : piece 9912 cell011 1858 620 := by decide +kernel
private theorem cell011_2478 : piece 9912 cell011 2478 619 := by decide +kernel
private theorem cell011_3097 : piece 9912 cell011 3097 620 := by decide +kernel
private theorem cell011_3717 : piece 9912 cell011 3717 619 := by decide +kernel
private theorem cell011_4336 : piece 9912 cell011 4336 620 := by decide +kernel
private theorem cell011_4956 : piece 9912 cell011 4956 619 := by decide +kernel
private theorem cell011_5575 : piece 9912 cell011 5575 620 := by decide +kernel
private theorem cell011_6195 : piece 9912 cell011 6195 619 := by decide +kernel
private theorem cell011_6814 : piece 9912 cell011 6814 620 := by decide +kernel
private theorem cell011_7434 : piece 9912 cell011 7434 619 := by decide +kernel
private theorem cell011_8053 : piece 9912 cell011 8053 620 := by decide +kernel
private theorem cell011_8673 : piece 9912 cell011 8673 619 := by decide +kernel
private theorem cell011_9292 : piece 9912 cell011 9292 620 := by decide +kernel
private theorem cell011_9912 : piece 9912 cell011 9912 619 := by decide +kernel
private theorem cell011_10531 : piece 9912 cell011 10531 620 := by decide +kernel
private theorem cell011_11151 : piece 9912 cell011 11151 619 := by decide +kernel
private theorem cell011_11770 : piece 9912 cell011 11770 620 := by decide +kernel
private theorem cell011_12390 : piece 9912 cell011 12390 619 := by decide +kernel
private theorem cell011_13009 : piece 9912 cell011 13009 620 := by decide +kernel
private theorem cell011_13629 : piece 9912 cell011 13629 619 := by decide +kernel
private theorem cell011_14248 : piece 9912 cell011 14248 620 := by decide +kernel
private theorem cell011_14868 : piece 9912 cell011 14868 619 := by decide +kernel
private theorem cell011_15487 : piece 9912 cell011 15487 620 := by decide +kernel
private theorem cell011_16107 : piece 9912 cell011 16107 619 := by decide +kernel
private theorem cell011_16726 : piece 9912 cell011 16726 620 := by decide +kernel
private theorem cell011_17346 : piece 9912 cell011 17346 619 := by decide +kernel
private theorem cell011_17965 : piece 9912 cell011 17965 620 := by decide +kernel
private theorem cell011_18585 : piece 9912 cell011 18585 620 := by decide +kernel
private theorem cell011_19205 : piece 9912 cell011 19205 620 := by decide +kernel

theorem cell011_ok : checked radius cell011 = true :=
  boxOK (R:=9912) (by decide +kernel) cell011_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell011_0 cell011_619) (joinPiece (m:=619) (n:=620) cell011_1239 cell011_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell011_2478 cell011_3097) (joinPiece (m:=619) (n:=620) cell011_3717 cell011_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell011_4956 cell011_5575) (joinPiece (m:=619) (n:=620) cell011_6195 cell011_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell011_7434 cell011_8053) (joinPiece (m:=619) (n:=620) cell011_8673 cell011_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell011_9912 cell011_10531) (joinPiece (m:=619) (n:=620) cell011_11151 cell011_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell011_12390 cell011_13009) (joinPiece (m:=619) (n:=620) cell011_13629 cell011_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell011_14868 cell011_15487) (joinPiece (m:=619) (n:=620) cell011_16107 cell011_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell011_17346 cell011_17965) (joinPiece (m:=620) (n:=620) cell011_18585 cell011_19205)))))

#print axioms cell011_ok

end GBCrowdBits.Wide
