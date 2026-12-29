import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell081 : Entry := ⟨31,2,0,
  [ spread 5792 37 6 0x166a89010c,
    spread 5792 37 31 0x166a89010c,
    spread 5792 61 11 0x14b6031ea99e469e,
    spread 5792 61 50 0x14b6031ea99e469e,
    spread 5792 73 27 0x103288554e000a26ae8,
    spread 5792 73 46 0x103288554e000a26ae8,
    spread 5792 97 22 0x1c144510748172860b9102074,
    spread 5792 97 75 0x1c144510748172860b9102074,
    spread 5792 109 33 0x1456c408d0c520c091610d801ce1,
    spread 5792 109 76 0x1456c408d0c520c091610d801ce1,
    spread 5792 157 28 0xc0aa9a231093924090e248d6301d98000308e0d,
    spread 5792 157 129 0xc0aa9a231093924090e248d6301d98000308e0d,
    spread 5792 421 29 0x4a454802800044811c8c06c8038223a5080030182400ae31081880ba4800af80800420f3c4888100202680101a872068206010624,
    spread 5792 313 25 0x11032de085a3440b040800ba9847440a1842905470459a1a3a411000c0402c95088339c917ec584,
    spread 5792 373 269 0xac8d004508a90104930eb40d04a70882808138c03860098421473514b889085c4a8c8bc0a933a2c18821950563e0,
    spread 5792 193 112 0x4048012cd0696ac2b0e08cf229028e456092b1c360805800,
    spread 5792 181 19 0x1b1c2c95654869ce010bce30230b0d83126a1001027008 ], [⟨5856,5792,32,0⟩]⟩

private theorem cell081_rules : rulesOK 5792 cell081 := by decide +kernel
private theorem cell081_0 : piece 5792 cell081 0 724 := by decide +kernel
private theorem cell081_724 : piece 5792 cell081 724 724 := by decide +kernel
private theorem cell081_1448 : piece 5792 cell081 1448 724 := by decide +kernel
private theorem cell081_2172 : piece 5792 cell081 2172 724 := by decide +kernel
private theorem cell081_2896 : piece 5792 cell081 2896 724 := by decide +kernel
private theorem cell081_3620 : piece 5792 cell081 3620 724 := by decide +kernel
private theorem cell081_4344 : piece 5792 cell081 4344 724 := by decide +kernel
private theorem cell081_5068 : piece 5792 cell081 5068 724 := by decide +kernel
private theorem cell081_5792 : piece 5792 cell081 5792 724 := by decide +kernel
private theorem cell081_6516 : piece 5792 cell081 6516 724 := by decide +kernel
private theorem cell081_7240 : piece 5792 cell081 7240 724 := by decide +kernel
private theorem cell081_7964 : piece 5792 cell081 7964 724 := by decide +kernel
private theorem cell081_8688 : piece 5792 cell081 8688 724 := by decide +kernel
private theorem cell081_9412 : piece 5792 cell081 9412 724 := by decide +kernel
private theorem cell081_10136 : piece 5792 cell081 10136 724 := by decide +kernel
private theorem cell081_10860 : piece 5792 cell081 10860 725 := by decide +kernel

theorem cell081_ok : checked radius cell081 = true :=
  boxOK (R:=5792) (by decide +kernel) cell081_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell081_0 cell081_724) (joinPiece (m:=724) (n:=724) cell081_1448 cell081_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell081_2896 cell081_3620) (joinPiece (m:=724) (n:=724) cell081_4344 cell081_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell081_5792 cell081_6516) (joinPiece (m:=724) (n:=724) cell081_7240 cell081_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell081_8688 cell081_9412) (joinPiece (m:=724) (n:=725) cell081_10136 cell081_10860))))

#print axioms cell081_ok

def cell082 : Entry := ⟨31,2,1,
  [ spread 9912 37 6 0x53166149,
    spread 9912 37 31 0x95881b700,
    spread 9912 61 11 0x32df48be7c3b420,
    spread 9912 61 50 0x18d16be0182409ed,
    spread 9912 73 27 0x4dd38404a047428864,
    spread 9912 73 46 0x2104d0451da950451c,
    spread 9912 97 22 0x119c05242f2690014130432b4,
    spread 9912 97 75 0x12e0b2975f100481248240461,
    spread 9912 109 33 0x18601f08d1c0922a24014f4a6180,
    spread 9912 109 76 0x8a04cc52825688b902921a1e024,
    spread 9912 157 28 0x89446c180103284771fcf90824140a306850448,
    spread 9912 157 129 0x1a89222b20a184281e54479334a8804e8007040a,
    spread 9912 181 162 0x42ca0038218fa25001e042b18172580034c44111c206,
    spread 9912 433 254 0xd121cc0584242d609b0c290157ca10eb860128001144996c200118c8094354bb444024d374820d463134a246102818c82504198379,
    spread 9912 193 81 0xe440178904195225b085088040ef8e6b0984048cb00d0134,
    spread 9912 433 179 0x3889c650d8b06c3a030a51404a2b680218060ae4e20b324788ec8e80282fd0208008c4138896042911c33bc0a82188071809200a9018,
    spread 9912 277 217 0x444a83aa7020ce00224c007d550808f2646950d112881898d0224229a03049a137068,
    spread 9912 13 5 0x8a6 ], [⟨9956,10029,41,38⟩]⟩

private theorem cell082_rules : rulesOK 9912 cell082 := by decide +kernel
private theorem cell082_0 : piece 9912 cell082 0 619 := by decide +kernel
private theorem cell082_619 : piece 9912 cell082 619 620 := by decide +kernel
private theorem cell082_1239 : piece 9912 cell082 1239 619 := by decide +kernel
private theorem cell082_1858 : piece 9912 cell082 1858 620 := by decide +kernel
private theorem cell082_2478 : piece 9912 cell082 2478 619 := by decide +kernel
private theorem cell082_3097 : piece 9912 cell082 3097 620 := by decide +kernel
private theorem cell082_3717 : piece 9912 cell082 3717 619 := by decide +kernel
private theorem cell082_4336 : piece 9912 cell082 4336 620 := by decide +kernel
private theorem cell082_4956 : piece 9912 cell082 4956 619 := by decide +kernel
private theorem cell082_5575 : piece 9912 cell082 5575 620 := by decide +kernel
private theorem cell082_6195 : piece 9912 cell082 6195 619 := by decide +kernel
private theorem cell082_6814 : piece 9912 cell082 6814 620 := by decide +kernel
private theorem cell082_7434 : piece 9912 cell082 7434 619 := by decide +kernel
private theorem cell082_8053 : piece 9912 cell082 8053 620 := by decide +kernel
private theorem cell082_8673 : piece 9912 cell082 8673 619 := by decide +kernel
private theorem cell082_9292 : piece 9912 cell082 9292 620 := by decide +kernel
private theorem cell082_9912 : piece 9912 cell082 9912 619 := by decide +kernel
private theorem cell082_10531 : piece 9912 cell082 10531 620 := by decide +kernel
private theorem cell082_11151 : piece 9912 cell082 11151 619 := by decide +kernel
private theorem cell082_11770 : piece 9912 cell082 11770 620 := by decide +kernel
private theorem cell082_12390 : piece 9912 cell082 12390 619 := by decide +kernel
private theorem cell082_13009 : piece 9912 cell082 13009 620 := by decide +kernel
private theorem cell082_13629 : piece 9912 cell082 13629 619 := by decide +kernel
private theorem cell082_14248 : piece 9912 cell082 14248 620 := by decide +kernel
private theorem cell082_14868 : piece 9912 cell082 14868 619 := by decide +kernel
private theorem cell082_15487 : piece 9912 cell082 15487 620 := by decide +kernel
private theorem cell082_16107 : piece 9912 cell082 16107 619 := by decide +kernel
private theorem cell082_16726 : piece 9912 cell082 16726 620 := by decide +kernel
private theorem cell082_17346 : piece 9912 cell082 17346 619 := by decide +kernel
private theorem cell082_17965 : piece 9912 cell082 17965 620 := by decide +kernel
private theorem cell082_18585 : piece 9912 cell082 18585 620 := by decide +kernel
private theorem cell082_19205 : piece 9912 cell082 19205 620 := by decide +kernel

theorem cell082_ok : checked radius cell082 = true :=
  boxOK (R:=9912) (by decide +kernel) cell082_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell082_0 cell082_619) (joinPiece (m:=619) (n:=620) cell082_1239 cell082_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell082_2478 cell082_3097) (joinPiece (m:=619) (n:=620) cell082_3717 cell082_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell082_4956 cell082_5575) (joinPiece (m:=619) (n:=620) cell082_6195 cell082_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell082_7434 cell082_8053) (joinPiece (m:=619) (n:=620) cell082_8673 cell082_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell082_9912 cell082_10531) (joinPiece (m:=619) (n:=620) cell082_11151 cell082_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell082_12390 cell082_13009) (joinPiece (m:=619) (n:=620) cell082_13629 cell082_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell082_14868 cell082_15487) (joinPiece (m:=619) (n:=620) cell082_16107 cell082_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell082_17346 cell082_17965) (joinPiece (m:=620) (n:=620) cell082_18585 cell082_19205)))))

#print axioms cell082_ok

def cell083 : Entry := ⟨31,2,2,
  [ spread 5792 37 6 0x2804dc3a1,
    spread 5792 37 31 0x440632c2b,
    spread 5792 61 11 0x1a5bfe914e285079,
    spread 5792 61 50 0x2adf58be78614a5,
    spread 5792 73 27 0x110003e8a0284799949,
    spread 5792 73 46 0x4c8100711530039f25,
    spread 5792 97 22 0x186ecc01c109600ca9300380b,
    spread 5792 97 75 0x5a0528ce1c23cb06084c0809,
    spread 5792 109 33 0x4201248801cdc11540e24516979,
    spread 5792 109 76 0x18f8f2324103a500401984844551,
    spread 5792 157 28 0x140af68b4a8028d10c08450047f003459288741,
    spread 5792 157 129 0x1001210118f604c9c103989d26e05908809ecc01,
    spread 5792 241 64 0x84a200a808028c04000e229800180c970d8a5040015b4958332822010c51,
    spread 5792 457 109 0x100730f02011504c88b3a19435000032682c01962150a021e26641e012108bba904200940294c15e7082da40a064198ea88d41479ac49631101,
    spread 5792 181 162 0x1431212000de0994c88000077071a02190400314841055,
    spread 5792 241 177 0x101204844049cc0e842a3c562c10800030111802c02e6b00000142180e325,
    spread 5792 13 8 0xb09 ], [⟨5792,5792,0,0⟩,⟨5280,6304,0,256⟩]⟩

private theorem cell083_rules : rulesOK 5792 cell083 := by decide +kernel
private theorem cell083_0 : piece 5792 cell083 0 724 := by decide +kernel
private theorem cell083_724 : piece 5792 cell083 724 724 := by decide +kernel
private theorem cell083_1448 : piece 5792 cell083 1448 724 := by decide +kernel
private theorem cell083_2172 : piece 5792 cell083 2172 724 := by decide +kernel
private theorem cell083_2896 : piece 5792 cell083 2896 724 := by decide +kernel
private theorem cell083_3620 : piece 5792 cell083 3620 724 := by decide +kernel
private theorem cell083_4344 : piece 5792 cell083 4344 724 := by decide +kernel
private theorem cell083_5068 : piece 5792 cell083 5068 724 := by decide +kernel
private theorem cell083_5792 : piece 5792 cell083 5792 724 := by decide +kernel
private theorem cell083_6516 : piece 5792 cell083 6516 724 := by decide +kernel
private theorem cell083_7240 : piece 5792 cell083 7240 724 := by decide +kernel
private theorem cell083_7964 : piece 5792 cell083 7964 724 := by decide +kernel
private theorem cell083_8688 : piece 5792 cell083 8688 724 := by decide +kernel
private theorem cell083_9412 : piece 5792 cell083 9412 724 := by decide +kernel
private theorem cell083_10136 : piece 5792 cell083 10136 724 := by decide +kernel
private theorem cell083_10860 : piece 5792 cell083 10860 725 := by decide +kernel

theorem cell083_ok : checked radius cell083 = true :=
  boxOK (R:=5792) (by decide +kernel) cell083_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell083_0 cell083_724) (joinPiece (m:=724) (n:=724) cell083_1448 cell083_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell083_2896 cell083_3620) (joinPiece (m:=724) (n:=724) cell083_4344 cell083_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell083_5792 cell083_6516) (joinPiece (m:=724) (n:=724) cell083_7240 cell083_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell083_8688 cell083_9412) (joinPiece (m:=724) (n:=725) cell083_10136 cell083_10860))))

#print axioms cell083_ok

end GBCrowdBits.Wide
