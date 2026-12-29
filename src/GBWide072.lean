import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell072 : Entry := ⟨23,5,0,
  [ spread 9912 37 6 0x3e60206c8,
    spread 9912 37 31 0x3e60206c8,
    spread 9912 61 11 0x111002601841a908,
    spread 9912 61 50 0x111002601841a908,
    spread 9912 73 27 0x1342562190c26544e0,
    spread 9912 73 46 0x1342562190c26544e0,
    spread 9912 97 22 0x4aa02058f45340b204a03c1c,
    spread 9912 97 75 0x4aa02058f45340b204a03c1c,
    spread 9912 109 33 0x1003984a220205d08e599e078c04,
    spread 9912 109 76 0x1003984a220205d08e599e078c04,
    spread 9912 157 28 0x200794222606710a52394611f10008885a245f2,
    spread 9912 157 129 0x200794222606710a52394611f10008885a245f2,
    spread 9912 181 19 0xa4044b44c20a4625108425211643188002c19c05c600f,
    spread 9912 181 162 0xa4044b44c20a4625108425211643188002c19c05c600f,
    spread 9912 349 136 0xaa0765080332c090030ddc4c00086d208822b11f21b02050c4535180a80980851251ddf466228828089cd20,
    spread 9912 13 8 0xb09 ], [⟨11572,9912,332,0⟩]⟩

private theorem cell072_rules : rulesOK 9912 cell072 := by decide +kernel
private theorem cell072_0 : piece 9912 cell072 0 619 := by decide +kernel
private theorem cell072_619 : piece 9912 cell072 619 620 := by decide +kernel
private theorem cell072_1239 : piece 9912 cell072 1239 619 := by decide +kernel
private theorem cell072_1858 : piece 9912 cell072 1858 620 := by decide +kernel
private theorem cell072_2478 : piece 9912 cell072 2478 619 := by decide +kernel
private theorem cell072_3097 : piece 9912 cell072 3097 620 := by decide +kernel
private theorem cell072_3717 : piece 9912 cell072 3717 619 := by decide +kernel
private theorem cell072_4336 : piece 9912 cell072 4336 620 := by decide +kernel
private theorem cell072_4956 : piece 9912 cell072 4956 619 := by decide +kernel
private theorem cell072_5575 : piece 9912 cell072 5575 620 := by decide +kernel
private theorem cell072_6195 : piece 9912 cell072 6195 619 := by decide +kernel
private theorem cell072_6814 : piece 9912 cell072 6814 620 := by decide +kernel
private theorem cell072_7434 : piece 9912 cell072 7434 619 := by decide +kernel
private theorem cell072_8053 : piece 9912 cell072 8053 620 := by decide +kernel
private theorem cell072_8673 : piece 9912 cell072 8673 619 := by decide +kernel
private theorem cell072_9292 : piece 9912 cell072 9292 620 := by decide +kernel
private theorem cell072_9912 : piece 9912 cell072 9912 619 := by decide +kernel
private theorem cell072_10531 : piece 9912 cell072 10531 620 := by decide +kernel
private theorem cell072_11151 : piece 9912 cell072 11151 619 := by decide +kernel
private theorem cell072_11770 : piece 9912 cell072 11770 620 := by decide +kernel
private theorem cell072_12390 : piece 9912 cell072 12390 619 := by decide +kernel
private theorem cell072_13009 : piece 9912 cell072 13009 620 := by decide +kernel
private theorem cell072_13629 : piece 9912 cell072 13629 619 := by decide +kernel
private theorem cell072_14248 : piece 9912 cell072 14248 620 := by decide +kernel
private theorem cell072_14868 : piece 9912 cell072 14868 619 := by decide +kernel
private theorem cell072_15487 : piece 9912 cell072 15487 620 := by decide +kernel
private theorem cell072_16107 : piece 9912 cell072 16107 619 := by decide +kernel
private theorem cell072_16726 : piece 9912 cell072 16726 620 := by decide +kernel
private theorem cell072_17346 : piece 9912 cell072 17346 619 := by decide +kernel
private theorem cell072_17965 : piece 9912 cell072 17965 620 := by decide +kernel
private theorem cell072_18585 : piece 9912 cell072 18585 620 := by decide +kernel
private theorem cell072_19205 : piece 9912 cell072 19205 620 := by decide +kernel

theorem cell072_ok : checked radius cell072 = true :=
  boxOK (R:=9912) (by decide +kernel) cell072_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell072_0 cell072_619) (joinPiece (m:=619) (n:=620) cell072_1239 cell072_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell072_2478 cell072_3097) (joinPiece (m:=619) (n:=620) cell072_3717 cell072_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell072_4956 cell072_5575) (joinPiece (m:=619) (n:=620) cell072_6195 cell072_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell072_7434 cell072_8053) (joinPiece (m:=619) (n:=620) cell072_8673 cell072_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell072_9912 cell072_10531) (joinPiece (m:=619) (n:=620) cell072_11151 cell072_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell072_12390 cell072_13009) (joinPiece (m:=619) (n:=620) cell072_13629 cell072_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell072_14868 cell072_15487) (joinPiece (m:=619) (n:=620) cell072_16107 cell072_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell072_17346 cell072_17965) (joinPiece (m:=620) (n:=620) cell072_18585 cell072_19205)))))

#print axioms cell072_ok

def cell073 : Entry := ⟨29,1,1,
  [ spread 5792 37 6 0x309782542,
    spread 5792 37 31 0x6d5c14012,
    spread 5792 61 11 0x9c20910006de0d4,
    spread 5792 61 50 0x1816188a047a4a4,
    spread 5792 73 27 0x4c443d50842378416,
    spread 5792 73 46 0x10500b87946024e8074,
    spread 5792 97 22 0xb00a0451bc04520235aa8c26,
    spread 5792 97 75 0x11418b9b5e6924000a37404,
    spread 5792 109 33 0xe6d11e9d8048133016002a0a411,
    spread 5792 109 76 0x176a80e00144004cc491308522bd,
    spread 5792 157 28 0x6e286300920008ac402de14530e0d04dc415c21,
    spread 5792 157 129 0x438c3884001404c4291c548225092b420e27e47,
    spread 5792 241 64 0x65202456402cf22d090211a34e6348665a0ab54d1080e2ac082134101938,
    spread 5792 421 392 0xa9cc5b4011ec4a6ae661418001045080d71809924b68088822a59149a02639818204909c0e104401105264060c142e13802088742,
    spread 5792 193 81 0x145c25780a5002d004328d07a90213a398ca02004a2aa2950,
    spread 5792 181 19 0x713268154d68270889e182180104e4a921ee60001ba1a ], []⟩

private theorem cell073_rules : rulesOK 5792 cell073 := by decide +kernel
private theorem cell073_0 : piece 5792 cell073 0 724 := by decide +kernel
private theorem cell073_724 : piece 5792 cell073 724 724 := by decide +kernel
private theorem cell073_1448 : piece 5792 cell073 1448 724 := by decide +kernel
private theorem cell073_2172 : piece 5792 cell073 2172 724 := by decide +kernel
private theorem cell073_2896 : piece 5792 cell073 2896 724 := by decide +kernel
private theorem cell073_3620 : piece 5792 cell073 3620 724 := by decide +kernel
private theorem cell073_4344 : piece 5792 cell073 4344 724 := by decide +kernel
private theorem cell073_5068 : piece 5792 cell073 5068 724 := by decide +kernel
private theorem cell073_5792 : piece 5792 cell073 5792 724 := by decide +kernel
private theorem cell073_6516 : piece 5792 cell073 6516 724 := by decide +kernel
private theorem cell073_7240 : piece 5792 cell073 7240 724 := by decide +kernel
private theorem cell073_7964 : piece 5792 cell073 7964 724 := by decide +kernel
private theorem cell073_8688 : piece 5792 cell073 8688 724 := by decide +kernel
private theorem cell073_9412 : piece 5792 cell073 9412 724 := by decide +kernel
private theorem cell073_10136 : piece 5792 cell073 10136 724 := by decide +kernel
private theorem cell073_10860 : piece 5792 cell073 10860 725 := by decide +kernel

theorem cell073_ok : checked radius cell073 = true :=
  boxOK (R:=5792) (by decide +kernel) cell073_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell073_0 cell073_724) (joinPiece (m:=724) (n:=724) cell073_1448 cell073_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell073_2896 cell073_3620) (joinPiece (m:=724) (n:=724) cell073_4344 cell073_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell073_5792 cell073_6516) (joinPiece (m:=724) (n:=724) cell073_7240 cell073_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell073_8688 cell073_9412) (joinPiece (m:=724) (n:=725) cell073_10136 cell073_10860))))

#print axioms cell073_ok

def cell074 : Entry := ⟨29,2,0,
  [ spread 5792 37 6 0x42650a316,
    spread 5792 37 31 0x42650a316,
    spread 5792 61 11 0x864080aa1a20440,
    spread 5792 61 50 0x864080aa1a20440,
    spread 5792 73 27 0x1462269985b30b0802,
    spread 5792 73 46 0x1462269985b30b0802,
    spread 5792 97 22 0xa2545492221409a37a280a06,
    spread 5792 97 75 0xa2545492221409a37a280a06,
    spread 5792 109 33 0xa02ba02a9616830c018103b3189,
    spread 5792 109 76 0xa02ba02a9616830c018103b3189,
    spread 5792 157 28 0x15c4188c07685460424947591c85208c20002cb1,
    spread 5792 157 129 0x15c4188c07685460424947591c85208c20002cb1,
    spread 5792 421 29 0x1a1298591584487a88190c1291a8654280516852fde0192da201151408a34906000008444198856d9fc10204a824805012d473a100,
    spread 5792 229 107 0x16020bd2b13820841089280fa2051c2ad1073050012602920d520578b1,
    spread 5792 241 64 0x181820040887449ecc629e4eecd305ca8085b722c0318fa686c919599873c,
    spread 5792 13 8 0x8a6 ], []⟩

private theorem cell074_rules : rulesOK 5792 cell074 := by decide +kernel
private theorem cell074_0 : piece 5792 cell074 0 724 := by decide +kernel
private theorem cell074_724 : piece 5792 cell074 724 724 := by decide +kernel
private theorem cell074_1448 : piece 5792 cell074 1448 724 := by decide +kernel
private theorem cell074_2172 : piece 5792 cell074 2172 724 := by decide +kernel
private theorem cell074_2896 : piece 5792 cell074 2896 724 := by decide +kernel
private theorem cell074_3620 : piece 5792 cell074 3620 724 := by decide +kernel
private theorem cell074_4344 : piece 5792 cell074 4344 724 := by decide +kernel
private theorem cell074_5068 : piece 5792 cell074 5068 724 := by decide +kernel
private theorem cell074_5792 : piece 5792 cell074 5792 724 := by decide +kernel
private theorem cell074_6516 : piece 5792 cell074 6516 724 := by decide +kernel
private theorem cell074_7240 : piece 5792 cell074 7240 724 := by decide +kernel
private theorem cell074_7964 : piece 5792 cell074 7964 724 := by decide +kernel
private theorem cell074_8688 : piece 5792 cell074 8688 724 := by decide +kernel
private theorem cell074_9412 : piece 5792 cell074 9412 724 := by decide +kernel
private theorem cell074_10136 : piece 5792 cell074 10136 724 := by decide +kernel
private theorem cell074_10860 : piece 5792 cell074 10860 725 := by decide +kernel

theorem cell074_ok : checked radius cell074 = true :=
  boxOK (R:=5792) (by decide +kernel) cell074_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell074_0 cell074_724) (joinPiece (m:=724) (n:=724) cell074_1448 cell074_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell074_2896 cell074_3620) (joinPiece (m:=724) (n:=724) cell074_4344 cell074_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell074_5792 cell074_6516) (joinPiece (m:=724) (n:=724) cell074_7240 cell074_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell074_8688 cell074_9412) (joinPiece (m:=724) (n:=725) cell074_10136 cell074_10860))))

#print axioms cell074_ok

end GBCrowdBits.Wide
