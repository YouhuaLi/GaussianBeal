import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell093 : Entry := ⟨43,2,0,
  [ spread 5792 37 6 0x4d81019f0,
    spread 5792 37 31 0x4d81019f0,
    spread 5792 61 11 0x88110144040084,
    spread 5792 61 50 0x88110144040084,
    spread 5792 73 27 0x1063020c40971995740,
    spread 5792 73 46 0x1063020c40971995740,
    spread 5792 97 22 0x71402b081536186f80903848,
    spread 5792 97 75 0x71402b081536186f80903848,
    spread 5792 109 33 0x10e0109280909545205e9d750a1,
    spread 5792 109 76 0x10e0109280909545205e9d750a1,
    spread 5792 157 28 0x10c36a16a4f693c71801c0b40b6000807080c11,
    spread 5792 157 129 0x10c36a16a4f693c71801c0b40b6000807080c11,
    spread 5792 181 19 0x10106ef66e58a0357809804b907023091144150b349006,
    spread 5792 313 25 0x34962079c151b819c7b086cd1409d9a0928d8bb02085080021a920b010f08109a0420628510b00,
    spread 5792 13 8 0x1294 ], []⟩

private theorem cell093_rules : rulesOK 5792 cell093 := by decide +kernel
private theorem cell093_0 : piece 5792 cell093 0 724 := by decide +kernel
private theorem cell093_724 : piece 5792 cell093 724 724 := by decide +kernel
private theorem cell093_1448 : piece 5792 cell093 1448 724 := by decide +kernel
private theorem cell093_2172 : piece 5792 cell093 2172 724 := by decide +kernel
private theorem cell093_2896 : piece 5792 cell093 2896 724 := by decide +kernel
private theorem cell093_3620 : piece 5792 cell093 3620 724 := by decide +kernel
private theorem cell093_4344 : piece 5792 cell093 4344 724 := by decide +kernel
private theorem cell093_5068 : piece 5792 cell093 5068 724 := by decide +kernel
private theorem cell093_5792 : piece 5792 cell093 5792 724 := by decide +kernel
private theorem cell093_6516 : piece 5792 cell093 6516 724 := by decide +kernel
private theorem cell093_7240 : piece 5792 cell093 7240 724 := by decide +kernel
private theorem cell093_7964 : piece 5792 cell093 7964 724 := by decide +kernel
private theorem cell093_8688 : piece 5792 cell093 8688 724 := by decide +kernel
private theorem cell093_9412 : piece 5792 cell093 9412 724 := by decide +kernel
private theorem cell093_10136 : piece 5792 cell093 10136 724 := by decide +kernel
private theorem cell093_10860 : piece 5792 cell093 10860 725 := by decide +kernel

theorem cell093_ok : checked radius cell093 = true :=
  boxOK (R:=5792) (by decide +kernel) cell093_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell093_0 cell093_724) (joinPiece (m:=724) (n:=724) cell093_1448 cell093_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell093_2896 cell093_3620) (joinPiece (m:=724) (n:=724) cell093_4344 cell093_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell093_5792 cell093_6516) (joinPiece (m:=724) (n:=724) cell093_7240 cell093_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell093_8688 cell093_9412) (joinPiece (m:=724) (n:=725) cell093_10136 cell093_10860))))

#print axioms cell093_ok

def cell094 : Entry := ⟨43,2,1,
  [ spread 9912 37 6 0x53166149,
    spread 9912 37 31 0x1002d5126a,
    spread 9912 61 11 0x32df48be7c3b420,
    spread 9912 61 50 0x970e154000921,
    spread 9912 73 27 0x464b58e200240cb4c4,
    spread 9912 73 46 0x59864ab08331213a,
    spread 9912 97 22 0xb5308320a002593d09280e62,
    spread 9912 97 75 0x3138fe4006aa883e21440011,
    spread 9912 109 33 0x1003984a220205d08e599e078c04,
    spread 9912 109 76 0x10c0493391002248ac310e0eb72,
    spread 9912 157 28 0x7810630012110ac0112a0e925fd41da02125d8,
    spread 9912 157 129 0x15d6074562409b05280c800234025940c064ba92,
    spread 9912 241 64 0x189040b4803060022008404c2a0a028100802000e81282c21221140106138,
    spread 9912 337 148 0x390c2320c8a005122831940c82450d2b12344041290e0411e3540b9ba835e042acb88f0120400a2e6049,
    spread 9912 181 19 0x11c00ca966388436284bc8a101701c0b0366014b044102,
    spread 9912 277 217 0xb1492000c3f98cea2a02a70000125531c2088062048a780413015f1c204d5b434a128,
    spread 9912 193 81 0x15e89214848202206e18ac38f2682521721e612098610204 ], []⟩

private theorem cell094_rules : rulesOK 9912 cell094 := by decide +kernel
private theorem cell094_0 : piece 9912 cell094 0 619 := by decide +kernel
private theorem cell094_619 : piece 9912 cell094 619 620 := by decide +kernel
private theorem cell094_1239 : piece 9912 cell094 1239 619 := by decide +kernel
private theorem cell094_1858 : piece 9912 cell094 1858 620 := by decide +kernel
private theorem cell094_2478 : piece 9912 cell094 2478 619 := by decide +kernel
private theorem cell094_3097 : piece 9912 cell094 3097 620 := by decide +kernel
private theorem cell094_3717 : piece 9912 cell094 3717 619 := by decide +kernel
private theorem cell094_4336 : piece 9912 cell094 4336 620 := by decide +kernel
private theorem cell094_4956 : piece 9912 cell094 4956 619 := by decide +kernel
private theorem cell094_5575 : piece 9912 cell094 5575 620 := by decide +kernel
private theorem cell094_6195 : piece 9912 cell094 6195 619 := by decide +kernel
private theorem cell094_6814 : piece 9912 cell094 6814 620 := by decide +kernel
private theorem cell094_7434 : piece 9912 cell094 7434 619 := by decide +kernel
private theorem cell094_8053 : piece 9912 cell094 8053 620 := by decide +kernel
private theorem cell094_8673 : piece 9912 cell094 8673 619 := by decide +kernel
private theorem cell094_9292 : piece 9912 cell094 9292 620 := by decide +kernel
private theorem cell094_9912 : piece 9912 cell094 9912 619 := by decide +kernel
private theorem cell094_10531 : piece 9912 cell094 10531 620 := by decide +kernel
private theorem cell094_11151 : piece 9912 cell094 11151 619 := by decide +kernel
private theorem cell094_11770 : piece 9912 cell094 11770 620 := by decide +kernel
private theorem cell094_12390 : piece 9912 cell094 12390 619 := by decide +kernel
private theorem cell094_13009 : piece 9912 cell094 13009 620 := by decide +kernel
private theorem cell094_13629 : piece 9912 cell094 13629 619 := by decide +kernel
private theorem cell094_14248 : piece 9912 cell094 14248 620 := by decide +kernel
private theorem cell094_14868 : piece 9912 cell094 14868 619 := by decide +kernel
private theorem cell094_15487 : piece 9912 cell094 15487 620 := by decide +kernel
private theorem cell094_16107 : piece 9912 cell094 16107 619 := by decide +kernel
private theorem cell094_16726 : piece 9912 cell094 16726 620 := by decide +kernel
private theorem cell094_17346 : piece 9912 cell094 17346 619 := by decide +kernel
private theorem cell094_17965 : piece 9912 cell094 17965 620 := by decide +kernel
private theorem cell094_18585 : piece 9912 cell094 18585 620 := by decide +kernel
private theorem cell094_19205 : piece 9912 cell094 19205 620 := by decide +kernel

theorem cell094_ok : checked radius cell094 = true :=
  boxOK (R:=9912) (by decide +kernel) cell094_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell094_0 cell094_619) (joinPiece (m:=619) (n:=620) cell094_1239 cell094_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell094_2478 cell094_3097) (joinPiece (m:=619) (n:=620) cell094_3717 cell094_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell094_4956 cell094_5575) (joinPiece (m:=619) (n:=620) cell094_6195 cell094_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell094_7434 cell094_8053) (joinPiece (m:=619) (n:=620) cell094_8673 cell094_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell094_9912 cell094_10531) (joinPiece (m:=619) (n:=620) cell094_11151 cell094_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell094_12390 cell094_13009) (joinPiece (m:=619) (n:=620) cell094_13629 cell094_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell094_14868 cell094_15487) (joinPiece (m:=619) (n:=620) cell094_16107 cell094_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell094_17346 cell094_17965) (joinPiece (m:=620) (n:=620) cell094_18585 cell094_19205)))))

#print axioms cell094_ok

def cell095 : Entry := ⟨47,1,1,
  [ spread 5792 37 6 0x309782542,
    spread 5792 37 31 0x1200a0ead8,
    spread 5792 61 11 0x1235e6eabb821d28,
    spread 5792 61 50 0x14b6031ea99e469e,
    spread 5792 73 27 0xb805c9018a78740282,
    spread 5792 73 46 0x1a087b10842af088c80,
    spread 5792 97 22 0xc8986600f4438c0a43c8984,
    spread 5792 97 75 0x86a59690d35111a24110c108,
    spread 5792 109 33 0xe6d11e9d8048133016002a0a411,
    spread 5792 109 76 0xf5128432248cc8008a001c055bb,
    spread 5792 157 28 0x10c36a16a4f693c71801c0b40b6000807080c11,
    spread 5792 157 129 0x3a9000c8913209338c30db328105844818232c5,
    spread 5792 421 29 0x13e0938098d4b37890380a03010004d43800208040204028c1051242001e0e0116001020c103d4810c20c0c5184000118481ac04c,
    spread 5792 457 109 0x24015c205c0c401b0805084320a420e74a94c004066e588a21a40e08b8ae0419615b8350b6b0a23f1dd0825be30b005488064842b000208185,
    spread 5792 337 189 0x10634895ea48291628a1140e328c7910010285010288947580e341cea0c24a8323b361018308021a00dc2,
    spread 5792 193 81 0xc1241954012004a70c40760214aeddc16002b05199aa8502 ], [⟨8896,2906,109,-2995⟩,⟨5776,5808,0,16⟩]⟩

private theorem cell095_rules : rulesOK 5792 cell095 := by decide +kernel
private theorem cell095_0 : piece 5792 cell095 0 724 := by decide +kernel
private theorem cell095_724 : piece 5792 cell095 724 724 := by decide +kernel
private theorem cell095_1448 : piece 5792 cell095 1448 724 := by decide +kernel
private theorem cell095_2172 : piece 5792 cell095 2172 724 := by decide +kernel
private theorem cell095_2896 : piece 5792 cell095 2896 724 := by decide +kernel
private theorem cell095_3620 : piece 5792 cell095 3620 724 := by decide +kernel
private theorem cell095_4344 : piece 5792 cell095 4344 724 := by decide +kernel
private theorem cell095_5068 : piece 5792 cell095 5068 724 := by decide +kernel
private theorem cell095_5792 : piece 5792 cell095 5792 724 := by decide +kernel
private theorem cell095_6516 : piece 5792 cell095 6516 724 := by decide +kernel
private theorem cell095_7240 : piece 5792 cell095 7240 724 := by decide +kernel
private theorem cell095_7964 : piece 5792 cell095 7964 724 := by decide +kernel
private theorem cell095_8688 : piece 5792 cell095 8688 724 := by decide +kernel
private theorem cell095_9412 : piece 5792 cell095 9412 724 := by decide +kernel
private theorem cell095_10136 : piece 5792 cell095 10136 724 := by decide +kernel
private theorem cell095_10860 : piece 5792 cell095 10860 725 := by decide +kernel

theorem cell095_ok : checked radius cell095 = true :=
  boxOK (R:=5792) (by decide +kernel) cell095_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell095_0 cell095_724) (joinPiece (m:=724) (n:=724) cell095_1448 cell095_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell095_2896 cell095_3620) (joinPiece (m:=724) (n:=724) cell095_4344 cell095_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell095_5792 cell095_6516) (joinPiece (m:=724) (n:=724) cell095_7240 cell095_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell095_8688 cell095_9412) (joinPiece (m:=724) (n:=725) cell095_10136 cell095_10860))))

#print axioms cell095_ok

end GBCrowdBits.Wide
