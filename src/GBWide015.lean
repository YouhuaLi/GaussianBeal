import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell015 : Entry := ⟨17,5,2,
  [ spread 9912 37 6 0x1a31429908,
    spread 9912 37 31 0x18c4c780c,
    spread 9912 61 11 0x970e154000921,
    spread 9912 61 50 0x101a12114c084018,
    spread 9912 73 27 0x10807a54f0944143058,
    spread 9912 73 46 0x40a314408bc9894839,
    spread 9912 97 22 0x1c144510748172860b9102074,
    spread 9912 97 75 0x114a91488381810b08e0db098,
    spread 9912 109 33 0xe6d11e9d8048133016002a0a411,
    spread 9912 109 76 0x10c0493391002248ac310e0eb72,
    spread 9912 157 28 0x444aa544904b17d511009714c08062384115948,
    spread 9912 157 129 0x341bb0007154628c06401aa0107914342351748,
    spread 9912 241 177 0x19100180204088942100245d0c402181302220064282004c8295ea8000,
    spread 9912 349 136 0xe8428840261965052612e0708124603485445536540bc38162feba411093a25490c400942000d7047020302,
    spread 9912 277 217 0xc42fa838245880d0028f801785f020c4006814810d12b0705121210c15e2be68102e,
    spread 9912 229 107 0x9c0c870482166808806c491f8c6a28a510815201a7aaa101442c01c64 ], []⟩

private theorem cell015_rules : rulesOK 9912 cell015 := by decide +kernel
private theorem cell015_0 : piece 9912 cell015 0 619 := by decide +kernel
private theorem cell015_619 : piece 9912 cell015 619 620 := by decide +kernel
private theorem cell015_1239 : piece 9912 cell015 1239 619 := by decide +kernel
private theorem cell015_1858 : piece 9912 cell015 1858 620 := by decide +kernel
private theorem cell015_2478 : piece 9912 cell015 2478 619 := by decide +kernel
private theorem cell015_3097 : piece 9912 cell015 3097 620 := by decide +kernel
private theorem cell015_3717 : piece 9912 cell015 3717 619 := by decide +kernel
private theorem cell015_4336 : piece 9912 cell015 4336 620 := by decide +kernel
private theorem cell015_4956 : piece 9912 cell015 4956 619 := by decide +kernel
private theorem cell015_5575 : piece 9912 cell015 5575 620 := by decide +kernel
private theorem cell015_6195 : piece 9912 cell015 6195 619 := by decide +kernel
private theorem cell015_6814 : piece 9912 cell015 6814 620 := by decide +kernel
private theorem cell015_7434 : piece 9912 cell015 7434 619 := by decide +kernel
private theorem cell015_8053 : piece 9912 cell015 8053 620 := by decide +kernel
private theorem cell015_8673 : piece 9912 cell015 8673 619 := by decide +kernel
private theorem cell015_9292 : piece 9912 cell015 9292 620 := by decide +kernel
private theorem cell015_9912 : piece 9912 cell015 9912 619 := by decide +kernel
private theorem cell015_10531 : piece 9912 cell015 10531 620 := by decide +kernel
private theorem cell015_11151 : piece 9912 cell015 11151 619 := by decide +kernel
private theorem cell015_11770 : piece 9912 cell015 11770 620 := by decide +kernel
private theorem cell015_12390 : piece 9912 cell015 12390 619 := by decide +kernel
private theorem cell015_13009 : piece 9912 cell015 13009 620 := by decide +kernel
private theorem cell015_13629 : piece 9912 cell015 13629 619 := by decide +kernel
private theorem cell015_14248 : piece 9912 cell015 14248 620 := by decide +kernel
private theorem cell015_14868 : piece 9912 cell015 14868 619 := by decide +kernel
private theorem cell015_15487 : piece 9912 cell015 15487 620 := by decide +kernel
private theorem cell015_16107 : piece 9912 cell015 16107 619 := by decide +kernel
private theorem cell015_16726 : piece 9912 cell015 16726 620 := by decide +kernel
private theorem cell015_17346 : piece 9912 cell015 17346 619 := by decide +kernel
private theorem cell015_17965 : piece 9912 cell015 17965 620 := by decide +kernel
private theorem cell015_18585 : piece 9912 cell015 18585 620 := by decide +kernel
private theorem cell015_19205 : piece 9912 cell015 19205 620 := by decide +kernel

theorem cell015_ok : checked radius cell015 = true :=
  boxOK (R:=9912) (by decide +kernel) cell015_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell015_0 cell015_619) (joinPiece (m:=619) (n:=620) cell015_1239 cell015_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell015_2478 cell015_3097) (joinPiece (m:=619) (n:=620) cell015_3717 cell015_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell015_4956 cell015_5575) (joinPiece (m:=619) (n:=620) cell015_6195 cell015_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell015_7434 cell015_8053) (joinPiece (m:=619) (n:=620) cell015_8673 cell015_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell015_9912 cell015_10531) (joinPiece (m:=619) (n:=620) cell015_11151 cell015_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell015_12390 cell015_13009) (joinPiece (m:=619) (n:=620) cell015_13629 cell015_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell015_14868 cell015_15487) (joinPiece (m:=619) (n:=620) cell015_16107 cell015_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell015_17346 cell015_17965) (joinPiece (m:=620) (n:=620) cell015_18585 cell015_19205)))))

#print axioms cell015_ok

def cell016 : Entry := ⟨17,5,3,
  [ spread 5792 37 6 0x4a19a3281,
    spread 5792 37 31 0x3e60206c8,
    spread 5792 61 11 0x1a5bfe914e285079,
    spread 5792 61 50 0x11b5638209c5a0ad,
    spread 5792 73 27 0x10e220113643a25d090,
    spread 5792 73 46 0xe4392a60504f801025,
    spread 5792 97 22 0x86a59690d35111a24110c108,
    spread 5792 97 75 0x128a1d5443108c73d04002454,
    spread 5792 109 33 0x1f1804008511baa01f28800ac16c,
    spread 5792 109 76 0x1080420ccc008299cba90664da18,
    spread 5792 157 28 0xbb4140aa28050e90960cd242b61032009022d8a,
    spread 5792 157 129 0x7b670d04400382134818386003482c2f06d039,
    spread 5792 181 162 0xa040080a100010386001c1401080006500000e100140,
    spread 5792 421 392 0x1902b12240853081088bc58480002137123c01a82204061050d0d129090c2443804001606c0002d821050509190808170808100088,
    spread 5792 13 5 0x1294,
    spread 5792 193 81 0x180a00261c8886601362101009c6802c11fd54293d150b252 ], []⟩

private theorem cell016_rules : rulesOK 5792 cell016 := by decide +kernel
private theorem cell016_0 : piece 5792 cell016 0 724 := by decide +kernel
private theorem cell016_724 : piece 5792 cell016 724 724 := by decide +kernel
private theorem cell016_1448 : piece 5792 cell016 1448 724 := by decide +kernel
private theorem cell016_2172 : piece 5792 cell016 2172 724 := by decide +kernel
private theorem cell016_2896 : piece 5792 cell016 2896 724 := by decide +kernel
private theorem cell016_3620 : piece 5792 cell016 3620 724 := by decide +kernel
private theorem cell016_4344 : piece 5792 cell016 4344 724 := by decide +kernel
private theorem cell016_5068 : piece 5792 cell016 5068 724 := by decide +kernel
private theorem cell016_5792 : piece 5792 cell016 5792 724 := by decide +kernel
private theorem cell016_6516 : piece 5792 cell016 6516 724 := by decide +kernel
private theorem cell016_7240 : piece 5792 cell016 7240 724 := by decide +kernel
private theorem cell016_7964 : piece 5792 cell016 7964 724 := by decide +kernel
private theorem cell016_8688 : piece 5792 cell016 8688 724 := by decide +kernel
private theorem cell016_9412 : piece 5792 cell016 9412 724 := by decide +kernel
private theorem cell016_10136 : piece 5792 cell016 10136 724 := by decide +kernel
private theorem cell016_10860 : piece 5792 cell016 10860 725 := by decide +kernel

theorem cell016_ok : checked radius cell016 = true :=
  boxOK (R:=5792) (by decide +kernel) cell016_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell016_0 cell016_724) (joinPiece (m:=724) (n:=724) cell016_1448 cell016_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell016_2896 cell016_3620) (joinPiece (m:=724) (n:=724) cell016_4344 cell016_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell016_5792 cell016_6516) (joinPiece (m:=724) (n:=724) cell016_7240 cell016_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell016_8688 cell016_9412) (joinPiece (m:=724) (n:=725) cell016_10136 cell016_10860))))

#print axioms cell016_ok

def cell017 : Entry := ⟨17,5,4,
  [ spread 9912 37 6 0x170ec8051,
    spread 9912 37 31 0x6d5c14012,
    spread 9912 61 11 0x52e107755d9eb12,
    spread 9912 61 50 0x18520a1008284058,
    spread 9912 73 27 0x464b58e200240cb4c4,
    spread 9912 73 46 0x4a6678850145f00023,
    spread 9912 97 22 0x119c05242f2690014130432b4,
    spread 9912 97 75 0x80bb140009259eb67460a200,
    spread 9912 109 33 0x82a4aa878c004e6479280111950,
    spread 9912 109 76 0xa2aad19c12618d013817040a808,
    spread 9912 157 28 0x8c443542a1100409e831001859983292c30bb16,
    spread 9912 157 129 0x460621c224c825691384416a68c144802e2032e,
    spread 9912 241 64 0x5904a510490101392019101306910862c080307e800000104000e40080,
    spread 9912 277 60 0x8c34513e4e30584f084030c8c105bf210c081420016e462a01dc0438c180038052633,
    spread 9912 409 143 0x19500d0020c643041321352c04500e0e414c1004b0078a0806e80a897564044a826e8a24c81c99b0652a1259681326d32840912,
    spread 9912 349 136 0x163061a800704a8680881210e820308a4a010843a2d2ca460a2090105f052381d3623e031028e2a4644b3c66,
    spread 9912 181 162 0x1040022012aa8da4a0820020a065564b01564fca4c8003 ], []⟩

private theorem cell017_rules : rulesOK 9912 cell017 := by decide +kernel
private theorem cell017_0 : piece 9912 cell017 0 619 := by decide +kernel
private theorem cell017_619 : piece 9912 cell017 619 620 := by decide +kernel
private theorem cell017_1239 : piece 9912 cell017 1239 619 := by decide +kernel
private theorem cell017_1858 : piece 9912 cell017 1858 620 := by decide +kernel
private theorem cell017_2478 : piece 9912 cell017 2478 619 := by decide +kernel
private theorem cell017_3097 : piece 9912 cell017 3097 620 := by decide +kernel
private theorem cell017_3717 : piece 9912 cell017 3717 619 := by decide +kernel
private theorem cell017_4336 : piece 9912 cell017 4336 620 := by decide +kernel
private theorem cell017_4956 : piece 9912 cell017 4956 619 := by decide +kernel
private theorem cell017_5575 : piece 9912 cell017 5575 620 := by decide +kernel
private theorem cell017_6195 : piece 9912 cell017 6195 619 := by decide +kernel
private theorem cell017_6814 : piece 9912 cell017 6814 620 := by decide +kernel
private theorem cell017_7434 : piece 9912 cell017 7434 619 := by decide +kernel
private theorem cell017_8053 : piece 9912 cell017 8053 620 := by decide +kernel
private theorem cell017_8673 : piece 9912 cell017 8673 619 := by decide +kernel
private theorem cell017_9292 : piece 9912 cell017 9292 620 := by decide +kernel
private theorem cell017_9912 : piece 9912 cell017 9912 619 := by decide +kernel
private theorem cell017_10531 : piece 9912 cell017 10531 620 := by decide +kernel
private theorem cell017_11151 : piece 9912 cell017 11151 619 := by decide +kernel
private theorem cell017_11770 : piece 9912 cell017 11770 620 := by decide +kernel
private theorem cell017_12390 : piece 9912 cell017 12390 619 := by decide +kernel
private theorem cell017_13009 : piece 9912 cell017 13009 620 := by decide +kernel
private theorem cell017_13629 : piece 9912 cell017 13629 619 := by decide +kernel
private theorem cell017_14248 : piece 9912 cell017 14248 620 := by decide +kernel
private theorem cell017_14868 : piece 9912 cell017 14868 619 := by decide +kernel
private theorem cell017_15487 : piece 9912 cell017 15487 620 := by decide +kernel
private theorem cell017_16107 : piece 9912 cell017 16107 619 := by decide +kernel
private theorem cell017_16726 : piece 9912 cell017 16726 620 := by decide +kernel
private theorem cell017_17346 : piece 9912 cell017 17346 619 := by decide +kernel
private theorem cell017_17965 : piece 9912 cell017 17965 620 := by decide +kernel
private theorem cell017_18585 : piece 9912 cell017 18585 620 := by decide +kernel
private theorem cell017_19205 : piece 9912 cell017 19205 620 := by decide +kernel

theorem cell017_ok : checked radius cell017 = true :=
  boxOK (R:=9912) (by decide +kernel) cell017_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell017_0 cell017_619) (joinPiece (m:=619) (n:=620) cell017_1239 cell017_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell017_2478 cell017_3097) (joinPiece (m:=619) (n:=620) cell017_3717 cell017_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell017_4956 cell017_5575) (joinPiece (m:=619) (n:=620) cell017_6195 cell017_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell017_7434 cell017_8053) (joinPiece (m:=619) (n:=620) cell017_8673 cell017_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell017_9912 cell017_10531) (joinPiece (m:=619) (n:=620) cell017_11151 cell017_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell017_12390 cell017_13009) (joinPiece (m:=619) (n:=620) cell017_13629 cell017_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell017_14868 cell017_15487) (joinPiece (m:=619) (n:=620) cell017_16107 cell017_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell017_17346 cell017_17965) (joinPiece (m:=620) (n:=620) cell017_18585 cell017_19205)))))

#print axioms cell017_ok

end GBCrowdBits.Wide
