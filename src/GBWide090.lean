import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell090 : Entry := ⟨41,2,0,
  [ spread 5792 37 6 0x8901984ce,
    spread 5792 37 31 0x8901984ce,
    spread 5792 61 11 0x18740a0209a00048,
    spread 5792 61 50 0x18740a0209a00048,
    spread 5792 73 27 0xcda809a50c8400e03c,
    spread 5792 73 46 0xcda809a50c8400e03c,
    spread 5792 97 22 0x406770a0523924642c416b0,
    spread 5792 97 75 0x406770a0523924642c416b0,
    spread 5792 109 33 0x1b075042820e602b59c215180025,
    spread 5792 109 76 0x1b075042820e602b59c215180025,
    spread 5792 157 28 0x10a608408464a8682cb142a830043158aa0cd709,
    spread 5792 157 129 0x10a608408464a8682cb142a830043158aa0cd709,
    spread 5792 457 109 0xdb381024a504c095009889d45212bc08209c89800322d71831410cae12c0c2506c5220a6010010056c4126a987132ec16c170a89023a34105,
    spread 5792 13 8 0x8a6,
    spread 5792 337 148 0x9033e2d41802e3923c524940ca24862a85b0014c42522400bc4328309012381b13413403c21208c194a4 ], [⟨8548,3708,1378,-1042⟩]⟩

private theorem cell090_rules : rulesOK 5792 cell090 := by decide +kernel
private theorem cell090_0 : piece 5792 cell090 0 724 := by decide +kernel
private theorem cell090_724 : piece 5792 cell090 724 724 := by decide +kernel
private theorem cell090_1448 : piece 5792 cell090 1448 724 := by decide +kernel
private theorem cell090_2172 : piece 5792 cell090 2172 724 := by decide +kernel
private theorem cell090_2896 : piece 5792 cell090 2896 724 := by decide +kernel
private theorem cell090_3620 : piece 5792 cell090 3620 724 := by decide +kernel
private theorem cell090_4344 : piece 5792 cell090 4344 724 := by decide +kernel
private theorem cell090_5068 : piece 5792 cell090 5068 724 := by decide +kernel
private theorem cell090_5792 : piece 5792 cell090 5792 724 := by decide +kernel
private theorem cell090_6516 : piece 5792 cell090 6516 724 := by decide +kernel
private theorem cell090_7240 : piece 5792 cell090 7240 724 := by decide +kernel
private theorem cell090_7964 : piece 5792 cell090 7964 724 := by decide +kernel
private theorem cell090_8688 : piece 5792 cell090 8688 724 := by decide +kernel
private theorem cell090_9412 : piece 5792 cell090 9412 724 := by decide +kernel
private theorem cell090_10136 : piece 5792 cell090 10136 724 := by decide +kernel
private theorem cell090_10860 : piece 5792 cell090 10860 725 := by decide +kernel

theorem cell090_ok : checked radius cell090 = true :=
  boxOK (R:=5792) (by decide +kernel) cell090_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell090_0 cell090_724) (joinPiece (m:=724) (n:=724) cell090_1448 cell090_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell090_2896 cell090_3620) (joinPiece (m:=724) (n:=724) cell090_4344 cell090_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell090_5792 cell090_6516) (joinPiece (m:=724) (n:=724) cell090_7240 cell090_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell090_8688 cell090_9412) (joinPiece (m:=724) (n:=725) cell090_10136 cell090_10860))))

#print axioms cell090_ok

def cell091 : Entry := ⟨41,2,1,
  [ spread 9912 37 6 0x2804dc3a1,
    spread 9912 37 31 0x309782542,
    spread 9912 61 11 0x327e49203c9f030,
    spread 9912 61 50 0x18d16be0182409ed,
    spread 9912 73 27 0x10e220113643a25d090,
    spread 9912 73 46 0x1100f1991222290681e,
    spread 9912 97 22 0x30011220c72225ce8104db32,
    spread 9912 97 75 0x7a0212b143a13028ec12107,
    spread 9912 109 33 0x172f02418801367b0a33218290,
    spread 9912 109 76 0x4c0205353010c537cd40244a648,
    spread 9912 157 28 0x1081128f5100cd0f2c4030120731663a0440d268,
    spread 9912 157 129 0xd02010c083707a99c1c0546829812a873849440,
    spread 9912 241 177 0x1290001580207402a00040463c0e101500400040d2801a024031102141168,
    spread 9912 421 29 0x1e094083411040131282ae19800f1c74ec124012028a508023022308a230010404b029a0001080541022a48140483488008a0041c,
    spread 9912 229 122 0x14088986970b18a1013aa05a818906978086058482d8cf235046003120,
    spread 9912 181 19 0x1b1c2c95654869ce010bce30230b0d83126a1001027008,
    spread 9912 13 5 0x1294 ], [⟨19471,10589,3959,-1641⟩]⟩

private theorem cell091_rules : rulesOK 9912 cell091 := by decide +kernel
private theorem cell091_0 : piece 9912 cell091 0 619 := by decide +kernel
private theorem cell091_619 : piece 9912 cell091 619 620 := by decide +kernel
private theorem cell091_1239 : piece 9912 cell091 1239 619 := by decide +kernel
private theorem cell091_1858 : piece 9912 cell091 1858 620 := by decide +kernel
private theorem cell091_2478 : piece 9912 cell091 2478 619 := by decide +kernel
private theorem cell091_3097 : piece 9912 cell091 3097 620 := by decide +kernel
private theorem cell091_3717 : piece 9912 cell091 3717 619 := by decide +kernel
private theorem cell091_4336 : piece 9912 cell091 4336 620 := by decide +kernel
private theorem cell091_4956 : piece 9912 cell091 4956 619 := by decide +kernel
private theorem cell091_5575 : piece 9912 cell091 5575 620 := by decide +kernel
private theorem cell091_6195 : piece 9912 cell091 6195 619 := by decide +kernel
private theorem cell091_6814 : piece 9912 cell091 6814 620 := by decide +kernel
private theorem cell091_7434 : piece 9912 cell091 7434 619 := by decide +kernel
private theorem cell091_8053 : piece 9912 cell091 8053 620 := by decide +kernel
private theorem cell091_8673 : piece 9912 cell091 8673 619 := by decide +kernel
private theorem cell091_9292 : piece 9912 cell091 9292 620 := by decide +kernel
private theorem cell091_9912 : piece 9912 cell091 9912 619 := by decide +kernel
private theorem cell091_10531 : piece 9912 cell091 10531 620 := by decide +kernel
private theorem cell091_11151 : piece 9912 cell091 11151 619 := by decide +kernel
private theorem cell091_11770 : piece 9912 cell091 11770 620 := by decide +kernel
private theorem cell091_12390 : piece 9912 cell091 12390 619 := by decide +kernel
private theorem cell091_13009 : piece 9912 cell091 13009 620 := by decide +kernel
private theorem cell091_13629 : piece 9912 cell091 13629 619 := by decide +kernel
private theorem cell091_14248 : piece 9912 cell091 14248 620 := by decide +kernel
private theorem cell091_14868 : piece 9912 cell091 14868 619 := by decide +kernel
private theorem cell091_15487 : piece 9912 cell091 15487 620 := by decide +kernel
private theorem cell091_16107 : piece 9912 cell091 16107 619 := by decide +kernel
private theorem cell091_16726 : piece 9912 cell091 16726 620 := by decide +kernel
private theorem cell091_17346 : piece 9912 cell091 17346 619 := by decide +kernel
private theorem cell091_17965 : piece 9912 cell091 17965 620 := by decide +kernel
private theorem cell091_18585 : piece 9912 cell091 18585 620 := by decide +kernel
private theorem cell091_19205 : piece 9912 cell091 19205 620 := by decide +kernel

theorem cell091_ok : checked radius cell091 = true :=
  boxOK (R:=9912) (by decide +kernel) cell091_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell091_0 cell091_619) (joinPiece (m:=619) (n:=620) cell091_1239 cell091_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell091_2478 cell091_3097) (joinPiece (m:=619) (n:=620) cell091_3717 cell091_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell091_4956 cell091_5575) (joinPiece (m:=619) (n:=620) cell091_6195 cell091_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell091_7434 cell091_8053) (joinPiece (m:=619) (n:=620) cell091_8673 cell091_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell091_9912 cell091_10531) (joinPiece (m:=619) (n:=620) cell091_11151 cell091_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell091_12390 cell091_13009) (joinPiece (m:=619) (n:=620) cell091_13629 cell091_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell091_14868 cell091_15487) (joinPiece (m:=619) (n:=620) cell091_16107 cell091_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell091_17346 cell091_17965) (joinPiece (m:=620) (n:=620) cell091_18585 cell091_19205)))))

#print axioms cell091_ok

def cell092 : Entry := ⟨43,1,1,
  [ spread 5792 37 6 0x95881b700,
    spread 5792 37 31 0x90ad34890,
    spread 5792 61 11 0x403609400184232,
    spread 5792 61 50 0x88116154040984,
    spread 5792 73 27 0x1a88a420569c0900e64,
    spread 5792 73 46 0xa0764c40e4214902f0,
    spread 5792 97 22 0x11e624c44801b6409d2d8840,
    spread 5792 97 75 0xe0f01481340b28bc68101548,
    spread 5792 109 33 0xc144244214166ea0cb08593069,
    spread 5792 109 76 0x18491f05093b218500401a1c88e1,
    spread 5792 157 28 0x43acc1546a308030550a34d0585498840841943,
    spread 5792 157 129 0xee10194928822010d20960a40e8804f31696909,
    spread 5792 421 29 0x109454f9230060aa904a0046b392286a30624ced0d0420a4b680c81d004152964b9222400042e6209e24138308940053909600e690,
    spread 5792 229 107 0x10802d9e244a0860024111397aaa0114a4c6810b151b90f0240e88c0a1,
    spread 5792 337 189 0x1300468049200f445401636c058253cf2b08120e2c691099cb844210806475071c626a52504620140501a ], []⟩

private theorem cell092_rules : rulesOK 5792 cell092 := by decide +kernel
private theorem cell092_0 : piece 5792 cell092 0 724 := by decide +kernel
private theorem cell092_724 : piece 5792 cell092 724 724 := by decide +kernel
private theorem cell092_1448 : piece 5792 cell092 1448 724 := by decide +kernel
private theorem cell092_2172 : piece 5792 cell092 2172 724 := by decide +kernel
private theorem cell092_2896 : piece 5792 cell092 2896 724 := by decide +kernel
private theorem cell092_3620 : piece 5792 cell092 3620 724 := by decide +kernel
private theorem cell092_4344 : piece 5792 cell092 4344 724 := by decide +kernel
private theorem cell092_5068 : piece 5792 cell092 5068 724 := by decide +kernel
private theorem cell092_5792 : piece 5792 cell092 5792 724 := by decide +kernel
private theorem cell092_6516 : piece 5792 cell092 6516 724 := by decide +kernel
private theorem cell092_7240 : piece 5792 cell092 7240 724 := by decide +kernel
private theorem cell092_7964 : piece 5792 cell092 7964 724 := by decide +kernel
private theorem cell092_8688 : piece 5792 cell092 8688 724 := by decide +kernel
private theorem cell092_9412 : piece 5792 cell092 9412 724 := by decide +kernel
private theorem cell092_10136 : piece 5792 cell092 10136 724 := by decide +kernel
private theorem cell092_10860 : piece 5792 cell092 10860 725 := by decide +kernel

theorem cell092_ok : checked radius cell092 = true :=
  boxOK (R:=5792) (by decide +kernel) cell092_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell092_0 cell092_724) (joinPiece (m:=724) (n:=724) cell092_1448 cell092_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell092_2896 cell092_3620) (joinPiece (m:=724) (n:=724) cell092_4344 cell092_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell092_5792 cell092_6516) (joinPiece (m:=724) (n:=724) cell092_7240 cell092_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell092_8688 cell092_9412) (joinPiece (m:=724) (n:=725) cell092_10136 cell092_10860))))

#print axioms cell092_ok

end GBCrowdBits.Wide
