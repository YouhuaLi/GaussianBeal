import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell069 : Entry := ⟨23,4,1,
  [ spread 9912 37 6 0x1710140e15,
    spread 9912 37 31 0x8901984ce,
    spread 9912 61 11 0x403609400184232,
    spread 9912 61 50 0x1000068b043ad00,
    spread 9912 73 27 0xa0764c40e4214902f0,
    spread 9912 73 46 0x1721233043549866800,
    spread 9912 97 22 0x15c893ea601044f900000e12a,
    spread 9912 97 75 0x100820280b4b62468508c3799,
    spread 9912 109 33 0x6d4b82c1186e82824901120c1e,
    spread 9912 109 76 0x2a62200527899c800c785549504,
    spread 9912 157 28 0x1d88451400b20066caf628438c14c402400ac499,
    spread 9912 157 129 0xa0418783ac9ca236801174c30a618060110e54,
    spread 9912 421 29 0xe0d800082400440009004344b3acd081091181273aa000d2088a20a884211800420a88a71820020c911e88026db068c23b08c0165,
    spread 9912 193 81 0x62ca0204600ac54041120c42db1519ea33413e4e8240930,
    spread 9912 13 5 0x7c0,
    spread 9912 337 189 0x68c06c404054408113102822252012466002230a32b8d90842510244d9c21bb866ca211dcdc2646f320,
    spread 9912 13 8 0x1c81 ], []⟩

private theorem cell069_rules : rulesOK 9912 cell069 := by decide +kernel
private theorem cell069_0 : piece 9912 cell069 0 619 := by decide +kernel
private theorem cell069_619 : piece 9912 cell069 619 620 := by decide +kernel
private theorem cell069_1239 : piece 9912 cell069 1239 619 := by decide +kernel
private theorem cell069_1858 : piece 9912 cell069 1858 620 := by decide +kernel
private theorem cell069_2478 : piece 9912 cell069 2478 619 := by decide +kernel
private theorem cell069_3097 : piece 9912 cell069 3097 620 := by decide +kernel
private theorem cell069_3717 : piece 9912 cell069 3717 619 := by decide +kernel
private theorem cell069_4336 : piece 9912 cell069 4336 620 := by decide +kernel
private theorem cell069_4956 : piece 9912 cell069 4956 619 := by decide +kernel
private theorem cell069_5575 : piece 9912 cell069 5575 620 := by decide +kernel
private theorem cell069_6195 : piece 9912 cell069 6195 619 := by decide +kernel
private theorem cell069_6814 : piece 9912 cell069 6814 620 := by decide +kernel
private theorem cell069_7434 : piece 9912 cell069 7434 619 := by decide +kernel
private theorem cell069_8053 : piece 9912 cell069 8053 620 := by decide +kernel
private theorem cell069_8673 : piece 9912 cell069 8673 619 := by decide +kernel
private theorem cell069_9292 : piece 9912 cell069 9292 620 := by decide +kernel
private theorem cell069_9912 : piece 9912 cell069 9912 619 := by decide +kernel
private theorem cell069_10531 : piece 9912 cell069 10531 620 := by decide +kernel
private theorem cell069_11151 : piece 9912 cell069 11151 619 := by decide +kernel
private theorem cell069_11770 : piece 9912 cell069 11770 620 := by decide +kernel
private theorem cell069_12390 : piece 9912 cell069 12390 619 := by decide +kernel
private theorem cell069_13009 : piece 9912 cell069 13009 620 := by decide +kernel
private theorem cell069_13629 : piece 9912 cell069 13629 619 := by decide +kernel
private theorem cell069_14248 : piece 9912 cell069 14248 620 := by decide +kernel
private theorem cell069_14868 : piece 9912 cell069 14868 619 := by decide +kernel
private theorem cell069_15487 : piece 9912 cell069 15487 620 := by decide +kernel
private theorem cell069_16107 : piece 9912 cell069 16107 619 := by decide +kernel
private theorem cell069_16726 : piece 9912 cell069 16726 620 := by decide +kernel
private theorem cell069_17346 : piece 9912 cell069 17346 619 := by decide +kernel
private theorem cell069_17965 : piece 9912 cell069 17965 620 := by decide +kernel
private theorem cell069_18585 : piece 9912 cell069 18585 620 := by decide +kernel
private theorem cell069_19205 : piece 9912 cell069 19205 620 := by decide +kernel

theorem cell069_ok : checked radius cell069 = true :=
  boxOK (R:=9912) (by decide +kernel) cell069_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell069_0 cell069_619) (joinPiece (m:=619) (n:=620) cell069_1239 cell069_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell069_2478 cell069_3097) (joinPiece (m:=619) (n:=620) cell069_3717 cell069_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell069_4956 cell069_5575) (joinPiece (m:=619) (n:=620) cell069_6195 cell069_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell069_7434 cell069_8053) (joinPiece (m:=619) (n:=620) cell069_8673 cell069_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell069_9912 cell069_10531) (joinPiece (m:=619) (n:=620) cell069_11151 cell069_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell069_12390 cell069_13009) (joinPiece (m:=619) (n:=620) cell069_13629 cell069_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell069_14868 cell069_15487) (joinPiece (m:=619) (n:=620) cell069_16107 cell069_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell069_17346 cell069_17965) (joinPiece (m:=620) (n:=620) cell069_18585 cell069_19205)))))

#print axioms cell069_ok

def cell070 : Entry := ⟨23,4,2,
  [ spread 5792 37 6 0x52b1b54,
    spread 5792 37 31 0x2804dc3a1,
    spread 5792 61 11 0x88110144040084,
    spread 5792 61 50 0x864080aa1a20440,
    spread 5792 73 27 0x4c443d50842378416,
    spread 5792 73 46 0x59864ab08331213a,
    spread 5792 97 22 0xcd43618a62a503002248013e,
    spread 5792 97 75 0x840e5811d050c48b22a5484c,
    spread 5792 109 33 0xa2aad19c12618d013817040a808,
    spread 5792 109 76 0xd560c90110bc74b058100218d84,
    spread 5792 157 28 0xc36a20723909426c462560aa0025151c88e500,
    spread 5792 157 129 0x2991034400c43c003046ce815af621a4b901a80,
    spread 5792 181 19 0x100d043181100115800284b1894685402904880780405,
    spread 5792 277 217 0x1b4a4689820a4c682270015bf0091b0302021a3c0143128c25ef212a01b04024b0a210,
    spread 5792 13 8 0xa52 ], []⟩

private theorem cell070_rules : rulesOK 5792 cell070 := by decide +kernel
private theorem cell070_0 : piece 5792 cell070 0 724 := by decide +kernel
private theorem cell070_724 : piece 5792 cell070 724 724 := by decide +kernel
private theorem cell070_1448 : piece 5792 cell070 1448 724 := by decide +kernel
private theorem cell070_2172 : piece 5792 cell070 2172 724 := by decide +kernel
private theorem cell070_2896 : piece 5792 cell070 2896 724 := by decide +kernel
private theorem cell070_3620 : piece 5792 cell070 3620 724 := by decide +kernel
private theorem cell070_4344 : piece 5792 cell070 4344 724 := by decide +kernel
private theorem cell070_5068 : piece 5792 cell070 5068 724 := by decide +kernel
private theorem cell070_5792 : piece 5792 cell070 5792 724 := by decide +kernel
private theorem cell070_6516 : piece 5792 cell070 6516 724 := by decide +kernel
private theorem cell070_7240 : piece 5792 cell070 7240 724 := by decide +kernel
private theorem cell070_7964 : piece 5792 cell070 7964 724 := by decide +kernel
private theorem cell070_8688 : piece 5792 cell070 8688 724 := by decide +kernel
private theorem cell070_9412 : piece 5792 cell070 9412 724 := by decide +kernel
private theorem cell070_10136 : piece 5792 cell070 10136 724 := by decide +kernel
private theorem cell070_10860 : piece 5792 cell070 10860 725 := by decide +kernel

theorem cell070_ok : checked radius cell070 = true :=
  boxOK (R:=5792) (by decide +kernel) cell070_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell070_0 cell070_724) (joinPiece (m:=724) (n:=724) cell070_1448 cell070_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell070_2896 cell070_3620) (joinPiece (m:=724) (n:=724) cell070_4344 cell070_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell070_5792 cell070_6516) (joinPiece (m:=724) (n:=724) cell070_7240 cell070_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell070_8688 cell070_9412) (joinPiece (m:=724) (n:=725) cell070_10136 cell070_10860))))

#print axioms cell070_ok

def cell071 : Entry := ⟨23,4,3,
  [ spread 9912 37 6 0x42650a316,
    spread 9912 37 31 0x53166149,
    spread 9912 61 11 0x11b5638209c5a0ad,
    spread 9912 61 50 0xec28d1ca23e56d6,
    spread 9912 73 27 0x69202852a17501608e,
    spread 9912 73 46 0x1e1246a04ce22822502,
    spread 9912 97 22 0x1ca242028579049835d030281,
    spread 9912 97 75 0x280a8215049a077d23011b48,
    spread 9912 109 33 0x41842c4508709287e085c451524,
    spread 9912 109 76 0x1219444ba019a44870d84021b890,
    spread 9912 157 28 0x53120640b7bd0882558200c58048ee50d008c0a,
    spread 9912 157 129 0x5601a0308270b0b085e98d85a014ce3e00d200,
    spread 9912 181 19 0x80614c255821203859c52180f0a40c400b0e220214e20,
    spread 9912 229 107 0x52a3a8c1004000c60488e202670001f9288a01905394ca39024fc0df4,
    spread 9912 373 269 0x18000d5000602340e03de2d14de061490a8b782322449744b50dc801e145134060847e18084c009109341c41116026,
    spread 9912 409 266 0xa1b4f9b62185fe3322682000480530b42002241de2216406258283400a1b400b508208a4488fc4000923a83591499500c0e138,
    spread 9912 13 5 0x1294,
    spread 9912 13 8 0x1944 ], [⟨9194,11111,29,278⟩]⟩

private theorem cell071_rules : rulesOK 9912 cell071 := by decide +kernel
private theorem cell071_0 : piece 9912 cell071 0 619 := by decide +kernel
private theorem cell071_619 : piece 9912 cell071 619 620 := by decide +kernel
private theorem cell071_1239 : piece 9912 cell071 1239 619 := by decide +kernel
private theorem cell071_1858 : piece 9912 cell071 1858 620 := by decide +kernel
private theorem cell071_2478 : piece 9912 cell071 2478 619 := by decide +kernel
private theorem cell071_3097 : piece 9912 cell071 3097 620 := by decide +kernel
private theorem cell071_3717 : piece 9912 cell071 3717 619 := by decide +kernel
private theorem cell071_4336 : piece 9912 cell071 4336 620 := by decide +kernel
private theorem cell071_4956 : piece 9912 cell071 4956 619 := by decide +kernel
private theorem cell071_5575 : piece 9912 cell071 5575 620 := by decide +kernel
private theorem cell071_6195 : piece 9912 cell071 6195 619 := by decide +kernel
private theorem cell071_6814 : piece 9912 cell071 6814 620 := by decide +kernel
private theorem cell071_7434 : piece 9912 cell071 7434 619 := by decide +kernel
private theorem cell071_8053 : piece 9912 cell071 8053 620 := by decide +kernel
private theorem cell071_8673 : piece 9912 cell071 8673 619 := by decide +kernel
private theorem cell071_9292 : piece 9912 cell071 9292 620 := by decide +kernel
private theorem cell071_9912 : piece 9912 cell071 9912 619 := by decide +kernel
private theorem cell071_10531 : piece 9912 cell071 10531 620 := by decide +kernel
private theorem cell071_11151 : piece 9912 cell071 11151 619 := by decide +kernel
private theorem cell071_11770 : piece 9912 cell071 11770 620 := by decide +kernel
private theorem cell071_12390 : piece 9912 cell071 12390 619 := by decide +kernel
private theorem cell071_13009 : piece 9912 cell071 13009 620 := by decide +kernel
private theorem cell071_13629 : piece 9912 cell071 13629 619 := by decide +kernel
private theorem cell071_14248 : piece 9912 cell071 14248 620 := by decide +kernel
private theorem cell071_14868 : piece 9912 cell071 14868 619 := by decide +kernel
private theorem cell071_15487 : piece 9912 cell071 15487 620 := by decide +kernel
private theorem cell071_16107 : piece 9912 cell071 16107 619 := by decide +kernel
private theorem cell071_16726 : piece 9912 cell071 16726 620 := by decide +kernel
private theorem cell071_17346 : piece 9912 cell071 17346 619 := by decide +kernel
private theorem cell071_17965 : piece 9912 cell071 17965 620 := by decide +kernel
private theorem cell071_18585 : piece 9912 cell071 18585 620 := by decide +kernel
private theorem cell071_19205 : piece 9912 cell071 19205 620 := by decide +kernel

theorem cell071_ok : checked radius cell071 = true :=
  boxOK (R:=9912) (by decide +kernel) cell071_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell071_0 cell071_619) (joinPiece (m:=619) (n:=620) cell071_1239 cell071_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell071_2478 cell071_3097) (joinPiece (m:=619) (n:=620) cell071_3717 cell071_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell071_4956 cell071_5575) (joinPiece (m:=619) (n:=620) cell071_6195 cell071_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell071_7434 cell071_8053) (joinPiece (m:=619) (n:=620) cell071_8673 cell071_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell071_9912 cell071_10531) (joinPiece (m:=619) (n:=620) cell071_11151 cell071_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell071_12390 cell071_13009) (joinPiece (m:=619) (n:=620) cell071_13629 cell071_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell071_14868 cell071_15487) (joinPiece (m:=619) (n:=620) cell071_16107 cell071_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell071_17346 cell071_17965) (joinPiece (m:=620) (n:=620) cell071_18585 cell071_19205)))))

#print axioms cell071_ok

end GBCrowdBits.Wide
