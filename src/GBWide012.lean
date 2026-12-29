import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell012 : Entry := ⟨17,4,4,
  [ spread 5792 37 6 0xab6352800,
    spread 5792 37 31 0x1a31429908,
    spread 5792 61 11 0x303e4f01249f930,
    spread 5792 61 50 0xcc8190de43606c6,
    spread 5792 73 27 0xc088d7a67022205904,
    spread 5792 73 46 0x3131cd2224049e210c,
    spread 5792 97 22 0xc84a9513448c282e2069c084,
    spread 5792 97 75 0x805240f2d2d971813a20142,
    spread 5792 109 33 0xfe70de202212184b8402232061,
    spread 5792 109 76 0xa02ba02a9616830c018103b3189,
    spread 5792 157 28 0x1e044d2812498741a331291640013060880b5991,
    spread 5792 157 129 0x3d00e90806904150410a4a7a1013c1b33908259,
    spread 5792 421 29 0x144a6213300320449684ec34a110c85612080298358094100800456b80d200477a3002a129044000dd810327c208c09a40084,
    spread 5792 421 392 0x68404200d08502dc08249000553401c0107271d02a1673e21444066601611b170423c203206c09202285080408808050494200c30,
    spread 5792 181 19 0x292285e3050b2730c57d0a90510454a103ef021217b2a,
    spread 5792 193 81 0x261f9741061ce0a9543a0064658124c4060134025e808448,
    spread 5792 193 112 0x4a602b30ad00d51ac1408c84e104c1ad2e4110a824c2e010 ], [⟨5536,5536,-64,0⟩,⟨6048,6048,64,0⟩]⟩

private theorem cell012_rules : rulesOK 5792 cell012 := by decide +kernel
private theorem cell012_0 : piece 5792 cell012 0 724 := by decide +kernel
private theorem cell012_724 : piece 5792 cell012 724 724 := by decide +kernel
private theorem cell012_1448 : piece 5792 cell012 1448 724 := by decide +kernel
private theorem cell012_2172 : piece 5792 cell012 2172 724 := by decide +kernel
private theorem cell012_2896 : piece 5792 cell012 2896 724 := by decide +kernel
private theorem cell012_3620 : piece 5792 cell012 3620 724 := by decide +kernel
private theorem cell012_4344 : piece 5792 cell012 4344 724 := by decide +kernel
private theorem cell012_5068 : piece 5792 cell012 5068 724 := by decide +kernel
private theorem cell012_5792 : piece 5792 cell012 5792 724 := by decide +kernel
private theorem cell012_6516 : piece 5792 cell012 6516 724 := by decide +kernel
private theorem cell012_7240 : piece 5792 cell012 7240 724 := by decide +kernel
private theorem cell012_7964 : piece 5792 cell012 7964 724 := by decide +kernel
private theorem cell012_8688 : piece 5792 cell012 8688 724 := by decide +kernel
private theorem cell012_9412 : piece 5792 cell012 9412 724 := by decide +kernel
private theorem cell012_10136 : piece 5792 cell012 10136 724 := by decide +kernel
private theorem cell012_10860 : piece 5792 cell012 10860 725 := by decide +kernel

theorem cell012_ok : checked radius cell012 = true :=
  boxOK (R:=5792) (by decide +kernel) cell012_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell012_0 cell012_724) (joinPiece (m:=724) (n:=724) cell012_1448 cell012_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell012_2896 cell012_3620) (joinPiece (m:=724) (n:=724) cell012_4344 cell012_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell012_5792 cell012_6516) (joinPiece (m:=724) (n:=724) cell012_7240 cell012_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell012_8688 cell012_9412) (joinPiece (m:=724) (n:=725) cell012_10136 cell012_10860))))

#print axioms cell012_ok

def cell013 : Entry := ⟨17,5,0,
  [ spread 9912 37 6 0x166a89010c,
    spread 9912 37 31 0x166a89010c,
    spread 9912 61 11 0x131086000a41b008,
    spread 9912 61 50 0x131086000a41b008,
    spread 9912 73 27 0x1a087b10842af088c80,
    spread 9912 73 46 0x1a087b10842af088c80,
    spread 9912 97 22 0x840e5811d050c48b22a5484c,
    spread 9912 97 75 0x840e5811d050c48b22a5484c,
    spread 9912 109 33 0xda0d400453e015762284008063e,
    spread 9912 109 76 0xda0d400453e015762284008063e,
    spread 9912 157 28 0x127b2c900cc51623202704008843a20c0659e046,
    spread 9912 157 129 0x127b2c900cc51623202704008843a20c0659e046,
    spread 9912 421 29 0x100142009514e4a28830180048060000802228a6d10c118080231504922018020c00a0c8810b4665d83431a0882286105022e41280,
    spread 9912 421 392 0x100142009514e4a28830180048060000802228a6d10c118080231504922018020c00a0c8810b4665d83431a0882286105022e41280,
    spread 9912 397 63 0x1c06406b36028bac29e848296c9230292803a093b4da12a8e09040680a5318288a8818a814c37c705000004ac95801002e4,
    spread 9912 181 19 0x1058214292784d9f6a36552f311574637d7368daea5885,
    spread 9912 13 8 0x435 ], []⟩

private theorem cell013_rules : rulesOK 9912 cell013 := by decide +kernel
private theorem cell013_0 : piece 9912 cell013 0 619 := by decide +kernel
private theorem cell013_619 : piece 9912 cell013 619 620 := by decide +kernel
private theorem cell013_1239 : piece 9912 cell013 1239 619 := by decide +kernel
private theorem cell013_1858 : piece 9912 cell013 1858 620 := by decide +kernel
private theorem cell013_2478 : piece 9912 cell013 2478 619 := by decide +kernel
private theorem cell013_3097 : piece 9912 cell013 3097 620 := by decide +kernel
private theorem cell013_3717 : piece 9912 cell013 3717 619 := by decide +kernel
private theorem cell013_4336 : piece 9912 cell013 4336 620 := by decide +kernel
private theorem cell013_4956 : piece 9912 cell013 4956 619 := by decide +kernel
private theorem cell013_5575 : piece 9912 cell013 5575 620 := by decide +kernel
private theorem cell013_6195 : piece 9912 cell013 6195 619 := by decide +kernel
private theorem cell013_6814 : piece 9912 cell013 6814 620 := by decide +kernel
private theorem cell013_7434 : piece 9912 cell013 7434 619 := by decide +kernel
private theorem cell013_8053 : piece 9912 cell013 8053 620 := by decide +kernel
private theorem cell013_8673 : piece 9912 cell013 8673 619 := by decide +kernel
private theorem cell013_9292 : piece 9912 cell013 9292 620 := by decide +kernel
private theorem cell013_9912 : piece 9912 cell013 9912 619 := by decide +kernel
private theorem cell013_10531 : piece 9912 cell013 10531 620 := by decide +kernel
private theorem cell013_11151 : piece 9912 cell013 11151 619 := by decide +kernel
private theorem cell013_11770 : piece 9912 cell013 11770 620 := by decide +kernel
private theorem cell013_12390 : piece 9912 cell013 12390 619 := by decide +kernel
private theorem cell013_13009 : piece 9912 cell013 13009 620 := by decide +kernel
private theorem cell013_13629 : piece 9912 cell013 13629 619 := by decide +kernel
private theorem cell013_14248 : piece 9912 cell013 14248 620 := by decide +kernel
private theorem cell013_14868 : piece 9912 cell013 14868 619 := by decide +kernel
private theorem cell013_15487 : piece 9912 cell013 15487 620 := by decide +kernel
private theorem cell013_16107 : piece 9912 cell013 16107 619 := by decide +kernel
private theorem cell013_16726 : piece 9912 cell013 16726 620 := by decide +kernel
private theorem cell013_17346 : piece 9912 cell013 17346 619 := by decide +kernel
private theorem cell013_17965 : piece 9912 cell013 17965 620 := by decide +kernel
private theorem cell013_18585 : piece 9912 cell013 18585 620 := by decide +kernel
private theorem cell013_19205 : piece 9912 cell013 19205 620 := by decide +kernel

theorem cell013_ok : checked radius cell013 = true :=
  boxOK (R:=9912) (by decide +kernel) cell013_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell013_0 cell013_619) (joinPiece (m:=619) (n:=620) cell013_1239 cell013_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell013_2478 cell013_3097) (joinPiece (m:=619) (n:=620) cell013_3717 cell013_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell013_4956 cell013_5575) (joinPiece (m:=619) (n:=620) cell013_6195 cell013_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell013_7434 cell013_8053) (joinPiece (m:=619) (n:=620) cell013_8673 cell013_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell013_9912 cell013_10531) (joinPiece (m:=619) (n:=620) cell013_11151 cell013_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell013_12390 cell013_13009) (joinPiece (m:=619) (n:=620) cell013_13629 cell013_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell013_14868 cell013_15487) (joinPiece (m:=619) (n:=620) cell013_16107 cell013_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell013_17346 cell013_17965) (joinPiece (m:=620) (n:=620) cell013_18585 cell013_19205)))))

#print axioms cell013_ok

def cell014 : Entry := ⟨17,5,1,
  [ spread 5792 37 6 0x440632c2b,
    spread 5792 37 31 0x1846483491,
    spread 5792 61 11 0x6ac956ff7961f86,
    spread 5792 61 50 0x864080aa1a20440,
    spread 5792 73 27 0x103288554e000a26ae8,
    spread 5792 73 46 0x1815450088c5e609039,
    spread 5792 97 22 0x100820280b4b62468508c3799,
    spread 5792 97 75 0xb00a0451bc04520235aa8c26,
    spread 5792 109 33 0x209415001a033204806e5e22d9d,
    spread 5792 109 76 0x2a62200527899c800c785549504,
    spread 5792 157 28 0x152190340043d622f2e040c0e34004aa902caa60,
    spread 5792 157 129 0x15c4188c07685460424947591c85208c20002cb1,
    spread 5792 181 162 0x18440800a128040403018210020a108108410041000080,
    spread 5792 373 104 0x19c1060c18276280920bb023e2c0c05483346e0987112130400080a024e490090803a40807dcc609e714fa95e10021,
    spread 5792 397 334 0x4159f2d9a64157844c8220f50a82078481aa5c0b6006462750000a4d32068481f4b11622612101506813a22020012240896,
    spread 5792 13 8 0x1123 ], []⟩

private theorem cell014_rules : rulesOK 5792 cell014 := by decide +kernel
private theorem cell014_0 : piece 5792 cell014 0 724 := by decide +kernel
private theorem cell014_724 : piece 5792 cell014 724 724 := by decide +kernel
private theorem cell014_1448 : piece 5792 cell014 1448 724 := by decide +kernel
private theorem cell014_2172 : piece 5792 cell014 2172 724 := by decide +kernel
private theorem cell014_2896 : piece 5792 cell014 2896 724 := by decide +kernel
private theorem cell014_3620 : piece 5792 cell014 3620 724 := by decide +kernel
private theorem cell014_4344 : piece 5792 cell014 4344 724 := by decide +kernel
private theorem cell014_5068 : piece 5792 cell014 5068 724 := by decide +kernel
private theorem cell014_5792 : piece 5792 cell014 5792 724 := by decide +kernel
private theorem cell014_6516 : piece 5792 cell014 6516 724 := by decide +kernel
private theorem cell014_7240 : piece 5792 cell014 7240 724 := by decide +kernel
private theorem cell014_7964 : piece 5792 cell014 7964 724 := by decide +kernel
private theorem cell014_8688 : piece 5792 cell014 8688 724 := by decide +kernel
private theorem cell014_9412 : piece 5792 cell014 9412 724 := by decide +kernel
private theorem cell014_10136 : piece 5792 cell014 10136 724 := by decide +kernel
private theorem cell014_10860 : piece 5792 cell014 10860 725 := by decide +kernel

theorem cell014_ok : checked radius cell014 = true :=
  boxOK (R:=5792) (by decide +kernel) cell014_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell014_0 cell014_724) (joinPiece (m:=724) (n:=724) cell014_1448 cell014_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell014_2896 cell014_3620) (joinPiece (m:=724) (n:=724) cell014_4344 cell014_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell014_5792 cell014_6516) (joinPiece (m:=724) (n:=724) cell014_7240 cell014_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell014_8688 cell014_9412) (joinPiece (m:=724) (n:=725) cell014_10136 cell014_10860))))

#print axioms cell014_ok

end GBCrowdBits.Wide
