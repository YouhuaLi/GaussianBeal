import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell006 : Entry := ⟨17,3,2,
  [ spread 9912 37 6 0x8901984ce,
    spread 9912 37 31 0xab6352800,
    spread 9912 61 11 0x3609000084030,
    spread 9912 61 50 0x9c20910006de0d4,
    spread 9912 73 27 0xf01c0084c2964056cc,
    spread 9912 73 46 0x702419e8c44028aa07,
    spread 9912 97 22 0xc841cc02a1961e4030b8b003,
    spread 9912 97 75 0x171813ac0080a1007112b48ba,
    spread 9912 109 33 0x106220a0703540119930eb130a1a,
    spread 9912 109 76 0x2a888486600802970209313c7c7,
    spread 9912 157 28 0xcde40442681d92e467020e4c81bc620212003,
    spread 9912 157 129 0x408da00020fd8248f0080a6acda224049e938a,
    spread 9912 241 64 0x1c80423422305180308000448a282250050040882a9082c01201040050522,
    spread 9912 193 112 0x14630c28626d81aa4230800258c9405596d20c5b602a08084,
    spread 9912 277 60 0x11062a1a50b9e400831412330280a602a7281201d09000288e068d44dd286aa1874a2a,
    spread 9912 13 5 0x1123 ], []⟩

private theorem cell006_rules : rulesOK 9912 cell006 := by decide +kernel
private theorem cell006_0 : piece 9912 cell006 0 619 := by decide +kernel
private theorem cell006_619 : piece 9912 cell006 619 620 := by decide +kernel
private theorem cell006_1239 : piece 9912 cell006 1239 619 := by decide +kernel
private theorem cell006_1858 : piece 9912 cell006 1858 620 := by decide +kernel
private theorem cell006_2478 : piece 9912 cell006 2478 619 := by decide +kernel
private theorem cell006_3097 : piece 9912 cell006 3097 620 := by decide +kernel
private theorem cell006_3717 : piece 9912 cell006 3717 619 := by decide +kernel
private theorem cell006_4336 : piece 9912 cell006 4336 620 := by decide +kernel
private theorem cell006_4956 : piece 9912 cell006 4956 619 := by decide +kernel
private theorem cell006_5575 : piece 9912 cell006 5575 620 := by decide +kernel
private theorem cell006_6195 : piece 9912 cell006 6195 619 := by decide +kernel
private theorem cell006_6814 : piece 9912 cell006 6814 620 := by decide +kernel
private theorem cell006_7434 : piece 9912 cell006 7434 619 := by decide +kernel
private theorem cell006_8053 : piece 9912 cell006 8053 620 := by decide +kernel
private theorem cell006_8673 : piece 9912 cell006 8673 619 := by decide +kernel
private theorem cell006_9292 : piece 9912 cell006 9292 620 := by decide +kernel
private theorem cell006_9912 : piece 9912 cell006 9912 619 := by decide +kernel
private theorem cell006_10531 : piece 9912 cell006 10531 620 := by decide +kernel
private theorem cell006_11151 : piece 9912 cell006 11151 619 := by decide +kernel
private theorem cell006_11770 : piece 9912 cell006 11770 620 := by decide +kernel
private theorem cell006_12390 : piece 9912 cell006 12390 619 := by decide +kernel
private theorem cell006_13009 : piece 9912 cell006 13009 620 := by decide +kernel
private theorem cell006_13629 : piece 9912 cell006 13629 619 := by decide +kernel
private theorem cell006_14248 : piece 9912 cell006 14248 620 := by decide +kernel
private theorem cell006_14868 : piece 9912 cell006 14868 619 := by decide +kernel
private theorem cell006_15487 : piece 9912 cell006 15487 620 := by decide +kernel
private theorem cell006_16107 : piece 9912 cell006 16107 619 := by decide +kernel
private theorem cell006_16726 : piece 9912 cell006 16726 620 := by decide +kernel
private theorem cell006_17346 : piece 9912 cell006 17346 619 := by decide +kernel
private theorem cell006_17965 : piece 9912 cell006 17965 620 := by decide +kernel
private theorem cell006_18585 : piece 9912 cell006 18585 620 := by decide +kernel
private theorem cell006_19205 : piece 9912 cell006 19205 620 := by decide +kernel

theorem cell006_ok : checked radius cell006 = true :=
  boxOK (R:=9912) (by decide +kernel) cell006_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell006_0 cell006_619) (joinPiece (m:=619) (n:=620) cell006_1239 cell006_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell006_2478 cell006_3097) (joinPiece (m:=619) (n:=620) cell006_3717 cell006_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell006_4956 cell006_5575) (joinPiece (m:=619) (n:=620) cell006_6195 cell006_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell006_7434 cell006_8053) (joinPiece (m:=619) (n:=620) cell006_8673 cell006_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell006_9912 cell006_10531) (joinPiece (m:=619) (n:=620) cell006_11151 cell006_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell006_12390 cell006_13009) (joinPiece (m:=619) (n:=620) cell006_13629 cell006_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell006_14868 cell006_15487) (joinPiece (m:=619) (n:=620) cell006_16107 cell006_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell006_17346 cell006_17965) (joinPiece (m:=620) (n:=620) cell006_18585 cell006_19205)))))

#print axioms cell006_ok

def cell007 : Entry := ⟨17,3,3,
  [ spread 5792 37 6 0x15922ad002,
    spread 5792 37 31 0x1cc8660244,
    spread 5792 61 11 0x30084000241b000,
    spread 5792 61 50 0x88110144040084,
    spread 5792 73 27 0xb805c9018a78740282,
    spread 5792 73 46 0x4c443d50842378416,
    spread 5792 97 22 0x40234e10c804a71914057343,
    spread 5792 97 75 0x12e0b2975f100481248240461,
    spread 5792 109 33 0x6194bca009151240e2c43e0186,
    spread 5792 109 76 0xd1a8845958d04148003c2d6322,
    spread 5792 157 28 0x140c402c29dc48068c0106a90442f7b409812328,
    spread 5792 157 129 0x6e921016e0afe925c152200d422120031820780,
    spread 5792 409 143 0x12383924d82b181405115108c1c01a220e582d9008788404a434a225b30780a08344211808007a2dc19a21ee2134b06944080b8,
    spread 5792 457 109 0xad20c53911960452a208e5049125200cc0c40428182cd5b9c170482403260000816326680be546e1942c086113c0384416480ec78834594042,
    spread 5792 181 19 0x16c1469c4c2c3444146801c084041301e4481ce058a138 ], []⟩

private theorem cell007_rules : rulesOK 5792 cell007 := by decide +kernel
private theorem cell007_0 : piece 5792 cell007 0 724 := by decide +kernel
private theorem cell007_724 : piece 5792 cell007 724 724 := by decide +kernel
private theorem cell007_1448 : piece 5792 cell007 1448 724 := by decide +kernel
private theorem cell007_2172 : piece 5792 cell007 2172 724 := by decide +kernel
private theorem cell007_2896 : piece 5792 cell007 2896 724 := by decide +kernel
private theorem cell007_3620 : piece 5792 cell007 3620 724 := by decide +kernel
private theorem cell007_4344 : piece 5792 cell007 4344 724 := by decide +kernel
private theorem cell007_5068 : piece 5792 cell007 5068 724 := by decide +kernel
private theorem cell007_5792 : piece 5792 cell007 5792 724 := by decide +kernel
private theorem cell007_6516 : piece 5792 cell007 6516 724 := by decide +kernel
private theorem cell007_7240 : piece 5792 cell007 7240 724 := by decide +kernel
private theorem cell007_7964 : piece 5792 cell007 7964 724 := by decide +kernel
private theorem cell007_8688 : piece 5792 cell007 8688 724 := by decide +kernel
private theorem cell007_9412 : piece 5792 cell007 9412 724 := by decide +kernel
private theorem cell007_10136 : piece 5792 cell007 10136 724 := by decide +kernel
private theorem cell007_10860 : piece 5792 cell007 10860 725 := by decide +kernel

theorem cell007_ok : checked radius cell007 = true :=
  boxOK (R:=5792) (by decide +kernel) cell007_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell007_0 cell007_724) (joinPiece (m:=724) (n:=724) cell007_1448 cell007_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell007_2896 cell007_3620) (joinPiece (m:=724) (n:=724) cell007_4344 cell007_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell007_5792 cell007_6516) (joinPiece (m:=724) (n:=724) cell007_7240 cell007_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell007_8688 cell007_9412) (joinPiece (m:=724) (n:=725) cell007_10136 cell007_10860))))

#print axioms cell007_ok

def cell008 : Entry := ⟨17,4,0,
  [ spread 5792 37 6 0x1961184a22,
    spread 5792 37 31 0x1961184a22,
    spread 5792 61 11 0x20078b00a4d10,
    spread 5792 61 50 0x20078b00a4d10,
    spread 5792 73 27 0x1063020c40971995740,
    spread 5792 73 46 0x1063020c40971995740,
    spread 5792 97 22 0xb5308320a002593d09280e62,
    spread 5792 97 75 0xb5308320a002593d09280e62,
    spread 5792 109 33 0x72050222b600122274da509e241,
    spread 5792 109 76 0x72050222b600122274da509e241,
    spread 5792 157 28 0x189f91c10b52429104a8e2508c80a0008470c709,
    spread 5792 157 129 0x189f91c10b52429104a8e2508c80a0008470c709,
    spread 5792 457 109 0xd28122350094c09b68981210ac1b2bec04202ee43e90b254283c212118f50815c0362400a6d200209982812b1c06203c428072052920004743,
    spread 5792 313 25 0x1c80054c00ab782e9a6a490a1100288d384c3453460588444d0c44250d0142e60b8022604991c48,
    spread 5792 181 162 0x4218020909780308ab4310140f0c058ec1563040408d2,
    spread 5792 193 112 0x20803b00b8d088700936a06025c33290c8408a2a91919d34 ], []⟩

private theorem cell008_rules : rulesOK 5792 cell008 := by decide +kernel
private theorem cell008_0 : piece 5792 cell008 0 724 := by decide +kernel
private theorem cell008_724 : piece 5792 cell008 724 724 := by decide +kernel
private theorem cell008_1448 : piece 5792 cell008 1448 724 := by decide +kernel
private theorem cell008_2172 : piece 5792 cell008 2172 724 := by decide +kernel
private theorem cell008_2896 : piece 5792 cell008 2896 724 := by decide +kernel
private theorem cell008_3620 : piece 5792 cell008 3620 724 := by decide +kernel
private theorem cell008_4344 : piece 5792 cell008 4344 724 := by decide +kernel
private theorem cell008_5068 : piece 5792 cell008 5068 724 := by decide +kernel
private theorem cell008_5792 : piece 5792 cell008 5792 724 := by decide +kernel
private theorem cell008_6516 : piece 5792 cell008 6516 724 := by decide +kernel
private theorem cell008_7240 : piece 5792 cell008 7240 724 := by decide +kernel
private theorem cell008_7964 : piece 5792 cell008 7964 724 := by decide +kernel
private theorem cell008_8688 : piece 5792 cell008 8688 724 := by decide +kernel
private theorem cell008_9412 : piece 5792 cell008 9412 724 := by decide +kernel
private theorem cell008_10136 : piece 5792 cell008 10136 724 := by decide +kernel
private theorem cell008_10860 : piece 5792 cell008 10860 725 := by decide +kernel

theorem cell008_ok : checked radius cell008 = true :=
  boxOK (R:=5792) (by decide +kernel) cell008_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell008_0 cell008_724) (joinPiece (m:=724) (n:=724) cell008_1448 cell008_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell008_2896 cell008_3620) (joinPiece (m:=724) (n:=724) cell008_4344 cell008_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell008_5792 cell008_6516) (joinPiece (m:=724) (n:=724) cell008_7240 cell008_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell008_8688 cell008_9412) (joinPiece (m:=724) (n:=725) cell008_10136 cell008_10860))))

#print axioms cell008_ok

end GBCrowdBits.Wide
