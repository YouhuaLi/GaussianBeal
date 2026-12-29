import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell075 : Entry := ⟨29,2,1,
  [ spread 9912 37 6 0x2804dc3a1,
    spread 9912 37 31 0xc078c8c60,
    spread 9912 61 11 0x327e49203c9f030,
    spread 9912 61 50 0x1134020209c1a009,
    spread 9912 73 27 0x3131cd2224049e210c,
    spread 9912 73 46 0x2104828c7950ded10,
    spread 9912 97 22 0x1336c8205ce91138c11220030,
    spread 9912 97 75 0x1407003254c01a420e00cdd87,
    spread 9912 109 33 0x1080420ccc008299cba90664da18,
    spread 9912 109 76 0x12cd88b1428308000c09427bc0b8,
    spread 9912 157 28 0x82474ad53a6125820320081894a0814c360869a,
    spread 9912 157 129 0xb3148701df49986ab10811890b1210202e20804,
    spread 9912 241 64 0x1de164830060020350418062808c0b1a3244a9e544226404a42804201a2,
    spread 9912 337 189 0x2c0c9070402401a7304400160ca0cd169aa04274c4610c62b34a488494aa2354b89a240424827222137,
    spread 9912 337 148 0x4819d140081203c474d5081eb0576740ab1e2081c2520808b12352c28904c0a630512280144c1310c271,
    spread 9912 181 19 0xd01c4c34e050981710a2a7a30812c928302000a300014,
    spread 9912 181 162 0x26452200b200dc070220162fa6fb606658a0dce5ca44c ], []⟩

private theorem cell075_rules : rulesOK 9912 cell075 := by decide +kernel
private theorem cell075_0 : piece 9912 cell075 0 619 := by decide +kernel
private theorem cell075_619 : piece 9912 cell075 619 620 := by decide +kernel
private theorem cell075_1239 : piece 9912 cell075 1239 619 := by decide +kernel
private theorem cell075_1858 : piece 9912 cell075 1858 620 := by decide +kernel
private theorem cell075_2478 : piece 9912 cell075 2478 619 := by decide +kernel
private theorem cell075_3097 : piece 9912 cell075 3097 620 := by decide +kernel
private theorem cell075_3717 : piece 9912 cell075 3717 619 := by decide +kernel
private theorem cell075_4336 : piece 9912 cell075 4336 620 := by decide +kernel
private theorem cell075_4956 : piece 9912 cell075 4956 619 := by decide +kernel
private theorem cell075_5575 : piece 9912 cell075 5575 620 := by decide +kernel
private theorem cell075_6195 : piece 9912 cell075 6195 619 := by decide +kernel
private theorem cell075_6814 : piece 9912 cell075 6814 620 := by decide +kernel
private theorem cell075_7434 : piece 9912 cell075 7434 619 := by decide +kernel
private theorem cell075_8053 : piece 9912 cell075 8053 620 := by decide +kernel
private theorem cell075_8673 : piece 9912 cell075 8673 619 := by decide +kernel
private theorem cell075_9292 : piece 9912 cell075 9292 620 := by decide +kernel
private theorem cell075_9912 : piece 9912 cell075 9912 619 := by decide +kernel
private theorem cell075_10531 : piece 9912 cell075 10531 620 := by decide +kernel
private theorem cell075_11151 : piece 9912 cell075 11151 619 := by decide +kernel
private theorem cell075_11770 : piece 9912 cell075 11770 620 := by decide +kernel
private theorem cell075_12390 : piece 9912 cell075 12390 619 := by decide +kernel
private theorem cell075_13009 : piece 9912 cell075 13009 620 := by decide +kernel
private theorem cell075_13629 : piece 9912 cell075 13629 619 := by decide +kernel
private theorem cell075_14248 : piece 9912 cell075 14248 620 := by decide +kernel
private theorem cell075_14868 : piece 9912 cell075 14868 619 := by decide +kernel
private theorem cell075_15487 : piece 9912 cell075 15487 620 := by decide +kernel
private theorem cell075_16107 : piece 9912 cell075 16107 619 := by decide +kernel
private theorem cell075_16726 : piece 9912 cell075 16726 620 := by decide +kernel
private theorem cell075_17346 : piece 9912 cell075 17346 619 := by decide +kernel
private theorem cell075_17965 : piece 9912 cell075 17965 620 := by decide +kernel
private theorem cell075_18585 : piece 9912 cell075 18585 620 := by decide +kernel
private theorem cell075_19205 : piece 9912 cell075 19205 620 := by decide +kernel

theorem cell075_ok : checked radius cell075 = true :=
  boxOK (R:=9912) (by decide +kernel) cell075_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell075_0 cell075_619) (joinPiece (m:=619) (n:=620) cell075_1239 cell075_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell075_2478 cell075_3097) (joinPiece (m:=619) (n:=620) cell075_3717 cell075_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell075_4956 cell075_5575) (joinPiece (m:=619) (n:=620) cell075_6195 cell075_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell075_7434 cell075_8053) (joinPiece (m:=619) (n:=620) cell075_8673 cell075_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell075_9912 cell075_10531) (joinPiece (m:=619) (n:=620) cell075_11151 cell075_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell075_12390 cell075_13009) (joinPiece (m:=619) (n:=620) cell075_13629 cell075_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell075_14868 cell075_15487) (joinPiece (m:=619) (n:=620) cell075_16107 cell075_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell075_17346 cell075_17965) (joinPiece (m:=620) (n:=620) cell075_18585 cell075_19205)))))

#print axioms cell075_ok

def cell076 : Entry := ⟨29,2,2,
  [ spread 5792 37 6 0x53166149,
    spread 5792 37 31 0xa1c0a023b,
    spread 5792 61 11 0x129087000a04108d,
    spread 5792 61 50 0x970e154000921,
    spread 5792 73 27 0x5497052012051426b3,
    spread 5792 73 46 0x84c0e596056644b01,
    spread 5792 97 22 0x10b3a80a26394804c21cb1009,
    spread 5792 97 75 0x188090492048023eba5341d3,
    spread 5792 109 33 0x4ac2415985164312269f4041009,
    spread 5792 109 76 0x111813a400195649731513084609,
    spread 5792 157 28 0x9001031af6445c710979b01290a242410342a09,
    spread 5792 157 129 0x648d4009008ca0c70851bd4d98013400a28846f,
    spread 5792 181 19 0x454945d102992180840412b1b414400b05000104401,
    spread 5792 397 334 0x1e00709409085c8821085b080d9c000ac89e5a4c01906ab05c5003428c8491044170d06580ea10281105829b0d686415c11f,
    spread 5792 277 217 0x1440ca384004a00c8124e25d12435a2481642f022cb27d3284840310168004429d303d,
    spread 5792 13 5 0x1c81 ], [⟨5792,5792,0,0⟩]⟩

private theorem cell076_rules : rulesOK 5792 cell076 := by decide +kernel
private theorem cell076_0 : piece 5792 cell076 0 724 := by decide +kernel
private theorem cell076_724 : piece 5792 cell076 724 724 := by decide +kernel
private theorem cell076_1448 : piece 5792 cell076 1448 724 := by decide +kernel
private theorem cell076_2172 : piece 5792 cell076 2172 724 := by decide +kernel
private theorem cell076_2896 : piece 5792 cell076 2896 724 := by decide +kernel
private theorem cell076_3620 : piece 5792 cell076 3620 724 := by decide +kernel
private theorem cell076_4344 : piece 5792 cell076 4344 724 := by decide +kernel
private theorem cell076_5068 : piece 5792 cell076 5068 724 := by decide +kernel
private theorem cell076_5792 : piece 5792 cell076 5792 724 := by decide +kernel
private theorem cell076_6516 : piece 5792 cell076 6516 724 := by decide +kernel
private theorem cell076_7240 : piece 5792 cell076 7240 724 := by decide +kernel
private theorem cell076_7964 : piece 5792 cell076 7964 724 := by decide +kernel
private theorem cell076_8688 : piece 5792 cell076 8688 724 := by decide +kernel
private theorem cell076_9412 : piece 5792 cell076 9412 724 := by decide +kernel
private theorem cell076_10136 : piece 5792 cell076 10136 724 := by decide +kernel
private theorem cell076_10860 : piece 5792 cell076 10860 725 := by decide +kernel

theorem cell076_ok : checked radius cell076 = true :=
  boxOK (R:=5792) (by decide +kernel) cell076_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell076_0 cell076_724) (joinPiece (m:=724) (n:=724) cell076_1448 cell076_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell076_2896 cell076_3620) (joinPiece (m:=724) (n:=724) cell076_4344 cell076_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell076_5792 cell076_6516) (joinPiece (m:=724) (n:=724) cell076_7240 cell076_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell076_8688 cell076_9412) (joinPiece (m:=724) (n:=725) cell076_10136 cell076_10860))))

#print axioms cell076_ok

def cell077 : Entry := ⟨29,3,0,
  [ spread 9912 37 6 0x1961184a22,
    spread 9912 37 31 0x1961184a22,
    spread 9912 61 11 0x2adf58be78614a5,
    spread 9912 61 50 0x2adf58be78614a5,
    spread 9912 73 27 0x902007c8281952709d,
    spread 9912 73 46 0x902007c8281952709d,
    spread 9912 97 22 0x5a61680254072c21241344aa,
    spread 9912 97 75 0x5a61680254072c21241344aa,
    spread 9912 109 33 0xda0d400453e015762284008063e,
    spread 9912 109 76 0xda0d400453e015762284008063e,
    spread 9912 157 28 0x6e921016e0afe925c152200d422120031820780,
    spread 9912 157 129 0x6e921016e0afe925c152200d422120031820780,
    spread 9912 421 29 0x1208a480307eb70cd00108817ed09416200c02020104005281611445841800c2290440182041a42058a012a1014400042d800188a,
    spread 9912 421 392 0x1208a480307eb70cd00108817ed09416200c02020104005281611445841800c2290440182041a42058a012a1014400042d800188a,
    spread 9912 337 148 0x1484fc07b0417d00700cd82d00219a5a40044100880eb188409a1e9312a8337410832135808023719862,
    spread 9912 409 266 0x122264215bd14994aab130062258c06ec230025a00dc1201a94e0008c44010019a3ca100d0ab04182102d104906c86bd0ad4c2a,
    spread 9912 13 8 0x51a ], [⟨16203,4026,2097,-1962⟩]⟩

private theorem cell077_rules : rulesOK 9912 cell077 := by decide +kernel
private theorem cell077_0 : piece 9912 cell077 0 619 := by decide +kernel
private theorem cell077_619 : piece 9912 cell077 619 620 := by decide +kernel
private theorem cell077_1239 : piece 9912 cell077 1239 619 := by decide +kernel
private theorem cell077_1858 : piece 9912 cell077 1858 620 := by decide +kernel
private theorem cell077_2478 : piece 9912 cell077 2478 619 := by decide +kernel
private theorem cell077_3097 : piece 9912 cell077 3097 620 := by decide +kernel
private theorem cell077_3717 : piece 9912 cell077 3717 619 := by decide +kernel
private theorem cell077_4336 : piece 9912 cell077 4336 620 := by decide +kernel
private theorem cell077_4956 : piece 9912 cell077 4956 619 := by decide +kernel
private theorem cell077_5575 : piece 9912 cell077 5575 620 := by decide +kernel
private theorem cell077_6195 : piece 9912 cell077 6195 619 := by decide +kernel
private theorem cell077_6814 : piece 9912 cell077 6814 620 := by decide +kernel
private theorem cell077_7434 : piece 9912 cell077 7434 619 := by decide +kernel
private theorem cell077_8053 : piece 9912 cell077 8053 620 := by decide +kernel
private theorem cell077_8673 : piece 9912 cell077 8673 619 := by decide +kernel
private theorem cell077_9292 : piece 9912 cell077 9292 620 := by decide +kernel
private theorem cell077_9912 : piece 9912 cell077 9912 619 := by decide +kernel
private theorem cell077_10531 : piece 9912 cell077 10531 620 := by decide +kernel
private theorem cell077_11151 : piece 9912 cell077 11151 619 := by decide +kernel
private theorem cell077_11770 : piece 9912 cell077 11770 620 := by decide +kernel
private theorem cell077_12390 : piece 9912 cell077 12390 619 := by decide +kernel
private theorem cell077_13009 : piece 9912 cell077 13009 620 := by decide +kernel
private theorem cell077_13629 : piece 9912 cell077 13629 619 := by decide +kernel
private theorem cell077_14248 : piece 9912 cell077 14248 620 := by decide +kernel
private theorem cell077_14868 : piece 9912 cell077 14868 619 := by decide +kernel
private theorem cell077_15487 : piece 9912 cell077 15487 620 := by decide +kernel
private theorem cell077_16107 : piece 9912 cell077 16107 619 := by decide +kernel
private theorem cell077_16726 : piece 9912 cell077 16726 620 := by decide +kernel
private theorem cell077_17346 : piece 9912 cell077 17346 619 := by decide +kernel
private theorem cell077_17965 : piece 9912 cell077 17965 620 := by decide +kernel
private theorem cell077_18585 : piece 9912 cell077 18585 620 := by decide +kernel
private theorem cell077_19205 : piece 9912 cell077 19205 620 := by decide +kernel

theorem cell077_ok : checked radius cell077 = true :=
  boxOK (R:=9912) (by decide +kernel) cell077_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell077_0 cell077_619) (joinPiece (m:=619) (n:=620) cell077_1239 cell077_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell077_2478 cell077_3097) (joinPiece (m:=619) (n:=620) cell077_3717 cell077_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell077_4956 cell077_5575) (joinPiece (m:=619) (n:=620) cell077_6195 cell077_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell077_7434 cell077_8053) (joinPiece (m:=619) (n:=620) cell077_8673 cell077_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell077_9912 cell077_10531) (joinPiece (m:=619) (n:=620) cell077_11151 cell077_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell077_12390 cell077_13009) (joinPiece (m:=619) (n:=620) cell077_13629 cell077_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell077_14868 cell077_15487) (joinPiece (m:=619) (n:=620) cell077_16107 cell077_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell077_17346 cell077_17965) (joinPiece (m:=620) (n:=620) cell077_18585 cell077_19205)))))

#print axioms cell077_ok

end GBCrowdBits.Wide
