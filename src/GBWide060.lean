import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell060 : Entry := ⟨23,1,1,
  [ spread 5792 37 6 0x11148621a6,
    spread 5792 37 31 0x4d81019f0,
    spread 5792 61 11 0x22c940347801000,
    spread 5792 61 50 0x600840ca2121602,
    spread 5792 73 27 0x1c823002a0256786524,
    spread 5792 73 46 0x464b58e200240cb4c4,
    spread 5792 97 22 0x420c220916222b2c25a69584,
    spread 5792 97 75 0xc8986600f4438c0a43c8984,
    spread 5792 109 33 0x72050222b600122274da509e241,
    spread 5792 109 76 0x142bae5e8128aa4240524201c21,
    spread 5792 157 28 0xc0aa9a231093924090e248d6301d98000308e0d,
    spread 5792 157 129 0xae004a05a2a272483518a629100431584a43207,
    spread 5792 337 148 0x226507e5e617a6c00832d18a2254b03088c106888312004a24280e682372c0e010f3134a0a52414a0200,
    spread 5792 181 162 0xa000314001030524d204317951423a064281cb0c8e02c,
    spread 5792 277 217 0x1c88a80b28622e0644a62868b00af04de1d6340851e09c4011800234c2145221800c43 ], [⟨10641,5847,2452,-2397⟩,⟨10392,9974,4391,-209⟩]⟩

private theorem cell060_rules : rulesOK 5792 cell060 := by decide +kernel
private theorem cell060_0 : piece 5792 cell060 0 724 := by decide +kernel
private theorem cell060_724 : piece 5792 cell060 724 724 := by decide +kernel
private theorem cell060_1448 : piece 5792 cell060 1448 724 := by decide +kernel
private theorem cell060_2172 : piece 5792 cell060 2172 724 := by decide +kernel
private theorem cell060_2896 : piece 5792 cell060 2896 724 := by decide +kernel
private theorem cell060_3620 : piece 5792 cell060 3620 724 := by decide +kernel
private theorem cell060_4344 : piece 5792 cell060 4344 724 := by decide +kernel
private theorem cell060_5068 : piece 5792 cell060 5068 724 := by decide +kernel
private theorem cell060_5792 : piece 5792 cell060 5792 724 := by decide +kernel
private theorem cell060_6516 : piece 5792 cell060 6516 724 := by decide +kernel
private theorem cell060_7240 : piece 5792 cell060 7240 724 := by decide +kernel
private theorem cell060_7964 : piece 5792 cell060 7964 724 := by decide +kernel
private theorem cell060_8688 : piece 5792 cell060 8688 724 := by decide +kernel
private theorem cell060_9412 : piece 5792 cell060 9412 724 := by decide +kernel
private theorem cell060_10136 : piece 5792 cell060 10136 724 := by decide +kernel
private theorem cell060_10860 : piece 5792 cell060 10860 725 := by decide +kernel

theorem cell060_ok : checked radius cell060 = true :=
  boxOK (R:=5792) (by decide +kernel) cell060_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell060_0 cell060_724) (joinPiece (m:=724) (n:=724) cell060_1448 cell060_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell060_2896 cell060_3620) (joinPiece (m:=724) (n:=724) cell060_4344 cell060_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell060_5792 cell060_6516) (joinPiece (m:=724) (n:=724) cell060_7240 cell060_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell060_8688 cell060_9412) (joinPiece (m:=724) (n:=725) cell060_10136 cell060_10860))))

#print axioms cell060_ok

def cell061 : Entry := ⟨23,2,0,
  [ spread 5792 37 6 0x1cc8660244,
    spread 5792 37 31 0x1cc8660244,
    spread 5792 61 11 0x1712867cba5bff1a,
    spread 5792 61 50 0x1712867cba5bff1a,
    spread 5792 73 27 0xcda809a50c8400e03c,
    spread 5792 73 46 0xcda809a50c8400e03c,
    spread 5792 97 22 0x5a61680254072c21241344aa,
    spread 5792 97 75 0x5a61680254072c21241344aa,
    spread 5792 109 33 0x900062a10e6b5019c105082b837,
    spread 5792 109 76 0x900062a10e6b5019c105082b837,
    spread 5792 157 28 0x1e044d2812498741a331291640013060880b5991,
    spread 5792 157 129 0x1e044d2812498741a331291640013060880b5991,
    spread 5792 181 19 0x19025dfc650a0312a4a08ad00100d2a1b07101aa01182,
    spread 5792 277 60 0x100604864416e1d7e822848d1e882004086217174278384c1a431811216000412632ab,
    spread 5792 421 392 0xb3032b0053964ac81ea4ea58004209353b82db88784232040b5c8ccc2004f00d00e081a62598b308a4f293c50280205400d22909c,
    spread 5792 229 107 0xc4040010839ea099048d8cb714d8c89c0b8ca1b1200d80540254a0113,
    spread 5792 337 189 0x1a492636dca42000047ad880017909942b2a102ac514064448388234c212c04d1c43226a07124122438a0 ], [⟨5776,5776,-8,-8⟩,⟨5776,5808,-8,8⟩]⟩

private theorem cell061_rules : rulesOK 5792 cell061 := by decide +kernel
private theorem cell061_0 : piece 5792 cell061 0 724 := by decide +kernel
private theorem cell061_724 : piece 5792 cell061 724 724 := by decide +kernel
private theorem cell061_1448 : piece 5792 cell061 1448 724 := by decide +kernel
private theorem cell061_2172 : piece 5792 cell061 2172 724 := by decide +kernel
private theorem cell061_2896 : piece 5792 cell061 2896 724 := by decide +kernel
private theorem cell061_3620 : piece 5792 cell061 3620 724 := by decide +kernel
private theorem cell061_4344 : piece 5792 cell061 4344 724 := by decide +kernel
private theorem cell061_5068 : piece 5792 cell061 5068 724 := by decide +kernel
private theorem cell061_5792 : piece 5792 cell061 5792 724 := by decide +kernel
private theorem cell061_6516 : piece 5792 cell061 6516 724 := by decide +kernel
private theorem cell061_7240 : piece 5792 cell061 7240 724 := by decide +kernel
private theorem cell061_7964 : piece 5792 cell061 7964 724 := by decide +kernel
private theorem cell061_8688 : piece 5792 cell061 8688 724 := by decide +kernel
private theorem cell061_9412 : piece 5792 cell061 9412 724 := by decide +kernel
private theorem cell061_10136 : piece 5792 cell061 10136 724 := by decide +kernel
private theorem cell061_10860 : piece 5792 cell061 10860 725 := by decide +kernel

theorem cell061_ok : checked radius cell061 = true :=
  boxOK (R:=5792) (by decide +kernel) cell061_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell061_0 cell061_724) (joinPiece (m:=724) (n:=724) cell061_1448 cell061_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell061_2896 cell061_3620) (joinPiece (m:=724) (n:=724) cell061_4344 cell061_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell061_5792 cell061_6516) (joinPiece (m:=724) (n:=724) cell061_7240 cell061_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell061_8688 cell061_9412) (joinPiece (m:=724) (n:=725) cell061_10136 cell061_10860))))

#print axioms cell061_ok

def cell062 : Entry := ⟨23,2,1,
  [ spread 9912 37 6 0x170ec8051,
    spread 9912 37 31 0x309782542,
    spread 9912 61 11 0x327e49203c9f030,
    spread 9912 61 50 0x970e154000921,
    spread 9912 73 27 0x10807a54f0944143058,
    spread 9912 73 46 0x1e0582511122663c022,
    spread 9912 97 22 0xef5d2c20044648243804a2c0,
    spread 9912 97 75 0x40234e10c804a71914057343,
    spread 9912 109 33 0x4e28c926b0023810c0a50a3f6,
    spread 9912 109 76 0x1320232762891f0a900864e00a42,
    spread 9912 157 28 0x1a121654f84146208e90158c7e52141445100802,
    spread 9912 157 129 0x12270e89228451904a4d82e3d24c040118069824,
    spread 9912 421 29 0xa7100143815a3013b34b440044190054c10063254c0ac020822332032a0c16064438e04cd211a4500130148150081288028018090,
    spread 9912 241 64 0x4010845097c414c4688e1a4541c380d094bb24080f2f0094020d4206b34,
    spread 9912 457 348 0x1128c24074d7a80416887d048b12114289825000012b8ca202ad925248808c3856200070051e6680c61603742ec2007c520017910dc46166144,
    spread 9912 193 81 0x111687000c01db122003c5c95081fd40b375c050b0830440,
    spread 9912 13 5 0xa52 ], []⟩

private theorem cell062_rules : rulesOK 9912 cell062 := by decide +kernel
private theorem cell062_0 : piece 9912 cell062 0 619 := by decide +kernel
private theorem cell062_619 : piece 9912 cell062 619 620 := by decide +kernel
private theorem cell062_1239 : piece 9912 cell062 1239 619 := by decide +kernel
private theorem cell062_1858 : piece 9912 cell062 1858 620 := by decide +kernel
private theorem cell062_2478 : piece 9912 cell062 2478 619 := by decide +kernel
private theorem cell062_3097 : piece 9912 cell062 3097 620 := by decide +kernel
private theorem cell062_3717 : piece 9912 cell062 3717 619 := by decide +kernel
private theorem cell062_4336 : piece 9912 cell062 4336 620 := by decide +kernel
private theorem cell062_4956 : piece 9912 cell062 4956 619 := by decide +kernel
private theorem cell062_5575 : piece 9912 cell062 5575 620 := by decide +kernel
private theorem cell062_6195 : piece 9912 cell062 6195 619 := by decide +kernel
private theorem cell062_6814 : piece 9912 cell062 6814 620 := by decide +kernel
private theorem cell062_7434 : piece 9912 cell062 7434 619 := by decide +kernel
private theorem cell062_8053 : piece 9912 cell062 8053 620 := by decide +kernel
private theorem cell062_8673 : piece 9912 cell062 8673 619 := by decide +kernel
private theorem cell062_9292 : piece 9912 cell062 9292 620 := by decide +kernel
private theorem cell062_9912 : piece 9912 cell062 9912 619 := by decide +kernel
private theorem cell062_10531 : piece 9912 cell062 10531 620 := by decide +kernel
private theorem cell062_11151 : piece 9912 cell062 11151 619 := by decide +kernel
private theorem cell062_11770 : piece 9912 cell062 11770 620 := by decide +kernel
private theorem cell062_12390 : piece 9912 cell062 12390 619 := by decide +kernel
private theorem cell062_13009 : piece 9912 cell062 13009 620 := by decide +kernel
private theorem cell062_13629 : piece 9912 cell062 13629 619 := by decide +kernel
private theorem cell062_14248 : piece 9912 cell062 14248 620 := by decide +kernel
private theorem cell062_14868 : piece 9912 cell062 14868 619 := by decide +kernel
private theorem cell062_15487 : piece 9912 cell062 15487 620 := by decide +kernel
private theorem cell062_16107 : piece 9912 cell062 16107 619 := by decide +kernel
private theorem cell062_16726 : piece 9912 cell062 16726 620 := by decide +kernel
private theorem cell062_17346 : piece 9912 cell062 17346 619 := by decide +kernel
private theorem cell062_17965 : piece 9912 cell062 17965 620 := by decide +kernel
private theorem cell062_18585 : piece 9912 cell062 18585 620 := by decide +kernel
private theorem cell062_19205 : piece 9912 cell062 19205 620 := by decide +kernel

theorem cell062_ok : checked radius cell062 = true :=
  boxOK (R:=9912) (by decide +kernel) cell062_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell062_0 cell062_619) (joinPiece (m:=619) (n:=620) cell062_1239 cell062_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell062_2478 cell062_3097) (joinPiece (m:=619) (n:=620) cell062_3717 cell062_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell062_4956 cell062_5575) (joinPiece (m:=619) (n:=620) cell062_6195 cell062_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell062_7434 cell062_8053) (joinPiece (m:=619) (n:=620) cell062_8673 cell062_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell062_9912 cell062_10531) (joinPiece (m:=619) (n:=620) cell062_11151 cell062_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell062_12390 cell062_13009) (joinPiece (m:=619) (n:=620) cell062_13629 cell062_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell062_14868 cell062_15487) (joinPiece (m:=619) (n:=620) cell062_16107 cell062_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell062_17346 cell062_17965) (joinPiece (m:=620) (n:=620) cell062_18585 cell062_19205)))))

#print axioms cell062_ok

end GBCrowdBits.Wide
