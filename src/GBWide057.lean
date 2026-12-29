import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell057 : Entry := ⟨19,6,2,
  [ spread 5792 37 6 0x90ad34890,
    spread 5792 37 31 0xf20017065,
    spread 5792 61 11 0x782851ca25ff697,
    spread 5792 61 50 0x52e107755d9eb12,
    spread 5792 73 27 0x4dd38404a047428864,
    spread 5792 73 46 0x1c41a02ba1528501258,
    spread 5792 97 22 0x92023758513a4086f0604803,
    spread 5792 97 75 0xb00a0451bc04520235aa8c26,
    spread 5792 109 33 0x106220a0703540119930eb130a1a,
    spread 5792 109 76 0x10c0493391002248ac310e0eb72,
    spread 5792 157 28 0xf2039fc90284288248c2911a0e4e700e0405030,
    spread 5792 157 129 0x858f09621048a21c443a2be20920405488e4432,
    spread 5792 241 64 0x1010040540cac00200008e5428c1940210501a00d00d73204091416001360,
    spread 5792 277 217 0x1a90a202bca42d14093d1a0410d10c269056928c22e227070420087439460434920e,
    spread 5792 397 334 0xc110b21f226114e343200eb6b982801c12812a84d7820858005e14090d0808dc90412f6422301a54808a0181c8895b8183,
    spread 5792 313 25 0x8828200290ad0a38a04f02001e380a2340190010aba146047318789bce4008857a102551e76509,
    spread 5792 13 5 0x7c0 ], []⟩

private theorem cell057_rules : rulesOK 5792 cell057 := by decide +kernel
private theorem cell057_0 : piece 5792 cell057 0 724 := by decide +kernel
private theorem cell057_724 : piece 5792 cell057 724 724 := by decide +kernel
private theorem cell057_1448 : piece 5792 cell057 1448 724 := by decide +kernel
private theorem cell057_2172 : piece 5792 cell057 2172 724 := by decide +kernel
private theorem cell057_2896 : piece 5792 cell057 2896 724 := by decide +kernel
private theorem cell057_3620 : piece 5792 cell057 3620 724 := by decide +kernel
private theorem cell057_4344 : piece 5792 cell057 4344 724 := by decide +kernel
private theorem cell057_5068 : piece 5792 cell057 5068 724 := by decide +kernel
private theorem cell057_5792 : piece 5792 cell057 5792 724 := by decide +kernel
private theorem cell057_6516 : piece 5792 cell057 6516 724 := by decide +kernel
private theorem cell057_7240 : piece 5792 cell057 7240 724 := by decide +kernel
private theorem cell057_7964 : piece 5792 cell057 7964 724 := by decide +kernel
private theorem cell057_8688 : piece 5792 cell057 8688 724 := by decide +kernel
private theorem cell057_9412 : piece 5792 cell057 9412 724 := by decide +kernel
private theorem cell057_10136 : piece 5792 cell057 10136 724 := by decide +kernel
private theorem cell057_10860 : piece 5792 cell057 10860 725 := by decide +kernel

theorem cell057_ok : checked radius cell057 = true :=
  boxOK (R:=5792) (by decide +kernel) cell057_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell057_0 cell057_724) (joinPiece (m:=724) (n:=724) cell057_1448 cell057_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell057_2896 cell057_3620) (joinPiece (m:=724) (n:=724) cell057_4344 cell057_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell057_5792 cell057_6516) (joinPiece (m:=724) (n:=724) cell057_7240 cell057_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell057_8688 cell057_9412) (joinPiece (m:=724) (n:=725) cell057_10136 cell057_10860))))

#print axioms cell057_ok

def cell058 : Entry := ⟨19,6,3,
  [ spread 9912 37 6 0x1a31429908,
    spread 9912 37 31 0x10a907a430,
    spread 9912 61 11 0x20078b00a4d10,
    spread 9912 61 50 0xde4090601f5a2c7,
    spread 9912 73 27 0x1c8a990c2611a90b20,
    spread 9912 73 46 0x1e1246a04ce22822502,
    spread 9912 97 22 0x1085da9c508116358c3006c00,
    spread 9912 97 75 0x11418b9b5e6924000a37404,
    spread 9912 109 33 0xfe70de202212184b8402232061,
    spread 9912 109 76 0x140b859586b00ce0055604106215,
    spread 9912 157 28 0x181309486a308022519462b049391516814801d5,
    spread 9912 157 129 0x3b6a04c100a5cc2482212552521144916c92043,
    spread 9912 181 162 0x2049680551110504c0820039e9a62540098442000a42d,
    spread 9912 313 288 0x464980bc87080a0d2112803344e4c4a2cc1b92646db060c80e5784014444420032705090438056,
    spread 9912 277 217 0x10180084a1899240d1e4c4c845ae4b618040185930b28f20071aa419902701c0435904,
    spread 9912 181 19 0x7010077921439d12e02082924714d428b1b512a2420b8,
    spread 9912 229 107 0xb0a86008040224c88148f5a092a1602912c0aee05201a8312da274386 ], []⟩

private theorem cell058_rules : rulesOK 9912 cell058 := by decide +kernel
private theorem cell058_0 : piece 9912 cell058 0 619 := by decide +kernel
private theorem cell058_619 : piece 9912 cell058 619 620 := by decide +kernel
private theorem cell058_1239 : piece 9912 cell058 1239 619 := by decide +kernel
private theorem cell058_1858 : piece 9912 cell058 1858 620 := by decide +kernel
private theorem cell058_2478 : piece 9912 cell058 2478 619 := by decide +kernel
private theorem cell058_3097 : piece 9912 cell058 3097 620 := by decide +kernel
private theorem cell058_3717 : piece 9912 cell058 3717 619 := by decide +kernel
private theorem cell058_4336 : piece 9912 cell058 4336 620 := by decide +kernel
private theorem cell058_4956 : piece 9912 cell058 4956 619 := by decide +kernel
private theorem cell058_5575 : piece 9912 cell058 5575 620 := by decide +kernel
private theorem cell058_6195 : piece 9912 cell058 6195 619 := by decide +kernel
private theorem cell058_6814 : piece 9912 cell058 6814 620 := by decide +kernel
private theorem cell058_7434 : piece 9912 cell058 7434 619 := by decide +kernel
private theorem cell058_8053 : piece 9912 cell058 8053 620 := by decide +kernel
private theorem cell058_8673 : piece 9912 cell058 8673 619 := by decide +kernel
private theorem cell058_9292 : piece 9912 cell058 9292 620 := by decide +kernel
private theorem cell058_9912 : piece 9912 cell058 9912 619 := by decide +kernel
private theorem cell058_10531 : piece 9912 cell058 10531 620 := by decide +kernel
private theorem cell058_11151 : piece 9912 cell058 11151 619 := by decide +kernel
private theorem cell058_11770 : piece 9912 cell058 11770 620 := by decide +kernel
private theorem cell058_12390 : piece 9912 cell058 12390 619 := by decide +kernel
private theorem cell058_13009 : piece 9912 cell058 13009 620 := by decide +kernel
private theorem cell058_13629 : piece 9912 cell058 13629 619 := by decide +kernel
private theorem cell058_14248 : piece 9912 cell058 14248 620 := by decide +kernel
private theorem cell058_14868 : piece 9912 cell058 14868 619 := by decide +kernel
private theorem cell058_15487 : piece 9912 cell058 15487 620 := by decide +kernel
private theorem cell058_16107 : piece 9912 cell058 16107 619 := by decide +kernel
private theorem cell058_16726 : piece 9912 cell058 16726 620 := by decide +kernel
private theorem cell058_17346 : piece 9912 cell058 17346 619 := by decide +kernel
private theorem cell058_17965 : piece 9912 cell058 17965 620 := by decide +kernel
private theorem cell058_18585 : piece 9912 cell058 18585 620 := by decide +kernel
private theorem cell058_19205 : piece 9912 cell058 19205 620 := by decide +kernel

theorem cell058_ok : checked radius cell058 = true :=
  boxOK (R:=9912) (by decide +kernel) cell058_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell058_0 cell058_619) (joinPiece (m:=619) (n:=620) cell058_1239 cell058_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell058_2478 cell058_3097) (joinPiece (m:=619) (n:=620) cell058_3717 cell058_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell058_4956 cell058_5575) (joinPiece (m:=619) (n:=620) cell058_6195 cell058_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell058_7434 cell058_8053) (joinPiece (m:=619) (n:=620) cell058_8673 cell058_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell058_9912 cell058_10531) (joinPiece (m:=619) (n:=620) cell058_11151 cell058_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell058_12390 cell058_13009) (joinPiece (m:=619) (n:=620) cell058_13629 cell058_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell058_14868 cell058_15487) (joinPiece (m:=619) (n:=620) cell058_16107 cell058_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell058_17346 cell058_17965) (joinPiece (m:=620) (n:=620) cell058_18585 cell058_19205)))))

#print axioms cell058_ok

def cell059 : Entry := ⟨19,7,0,
  [ spread 9912 37 6 0x1002d5126a,
    spread 9912 37 31 0x1002d5126a,
    spread 9912 61 11 0x14b6031ea99e469e,
    spread 9912 61 50 0x14b6031ea99e469e,
    spread 9912 73 27 0x84c0e596056644b01,
    spread 9912 73 46 0x84c0e596056644b01,
    spread 9912 97 22 0x15c893ea601044f900000e12a,
    spread 9912 97 75 0x15c893ea601044f900000e12a,
    spread 9912 109 33 0x172f02418801367b0a33218290,
    spread 9912 109 76 0x172f02418801367b0a33218290,
    spread 9912 157 28 0xcde40442681d92e467020e4c81bc620212003,
    spread 9912 157 129 0xcde40442681d92e467020e4c81bc620212003,
    spread 9912 421 29 0x141020343e0900055216485822000c1501082f0ad5406f024405406260e04c2ad142424513bc21378848400c7830c031800823c931,
    spread 9912 433 179 0x181c0980e4c80c108d60ce28b005c61a2920016718810d51655260a0f110925d10431045922c4808320626025319d9580148341be0580,
    spread 9912 229 122 0x4d00c0ab10b8047b5452805210f3095b01e092060a839ac849810500a,
    spread 9912 193 81 0x180a00261c8886601362101009c6802c11fd54293d150b252,
    spread 9912 181 19 0x183430148348a024232203304a0e858f7dc7188e4814c3,
    spread 9912 13 8 0x8a6 ], []⟩

private theorem cell059_rules : rulesOK 9912 cell059 := by decide +kernel
private theorem cell059_0 : piece 9912 cell059 0 619 := by decide +kernel
private theorem cell059_619 : piece 9912 cell059 619 620 := by decide +kernel
private theorem cell059_1239 : piece 9912 cell059 1239 619 := by decide +kernel
private theorem cell059_1858 : piece 9912 cell059 1858 620 := by decide +kernel
private theorem cell059_2478 : piece 9912 cell059 2478 619 := by decide +kernel
private theorem cell059_3097 : piece 9912 cell059 3097 620 := by decide +kernel
private theorem cell059_3717 : piece 9912 cell059 3717 619 := by decide +kernel
private theorem cell059_4336 : piece 9912 cell059 4336 620 := by decide +kernel
private theorem cell059_4956 : piece 9912 cell059 4956 619 := by decide +kernel
private theorem cell059_5575 : piece 9912 cell059 5575 620 := by decide +kernel
private theorem cell059_6195 : piece 9912 cell059 6195 619 := by decide +kernel
private theorem cell059_6814 : piece 9912 cell059 6814 620 := by decide +kernel
private theorem cell059_7434 : piece 9912 cell059 7434 619 := by decide +kernel
private theorem cell059_8053 : piece 9912 cell059 8053 620 := by decide +kernel
private theorem cell059_8673 : piece 9912 cell059 8673 619 := by decide +kernel
private theorem cell059_9292 : piece 9912 cell059 9292 620 := by decide +kernel
private theorem cell059_9912 : piece 9912 cell059 9912 619 := by decide +kernel
private theorem cell059_10531 : piece 9912 cell059 10531 620 := by decide +kernel
private theorem cell059_11151 : piece 9912 cell059 11151 619 := by decide +kernel
private theorem cell059_11770 : piece 9912 cell059 11770 620 := by decide +kernel
private theorem cell059_12390 : piece 9912 cell059 12390 619 := by decide +kernel
private theorem cell059_13009 : piece 9912 cell059 13009 620 := by decide +kernel
private theorem cell059_13629 : piece 9912 cell059 13629 619 := by decide +kernel
private theorem cell059_14248 : piece 9912 cell059 14248 620 := by decide +kernel
private theorem cell059_14868 : piece 9912 cell059 14868 619 := by decide +kernel
private theorem cell059_15487 : piece 9912 cell059 15487 620 := by decide +kernel
private theorem cell059_16107 : piece 9912 cell059 16107 619 := by decide +kernel
private theorem cell059_16726 : piece 9912 cell059 16726 620 := by decide +kernel
private theorem cell059_17346 : piece 9912 cell059 17346 619 := by decide +kernel
private theorem cell059_17965 : piece 9912 cell059 17965 620 := by decide +kernel
private theorem cell059_18585 : piece 9912 cell059 18585 620 := by decide +kernel
private theorem cell059_19205 : piece 9912 cell059 19205 620 := by decide +kernel

theorem cell059_ok : checked radius cell059 = true :=
  boxOK (R:=9912) (by decide +kernel) cell059_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell059_0 cell059_619) (joinPiece (m:=619) (n:=620) cell059_1239 cell059_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell059_2478 cell059_3097) (joinPiece (m:=619) (n:=620) cell059_3717 cell059_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell059_4956 cell059_5575) (joinPiece (m:=619) (n:=620) cell059_6195 cell059_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell059_7434 cell059_8053) (joinPiece (m:=619) (n:=620) cell059_8673 cell059_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell059_9912 cell059_10531) (joinPiece (m:=619) (n:=620) cell059_11151 cell059_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell059_12390 cell059_13009) (joinPiece (m:=619) (n:=620) cell059_13629 cell059_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell059_14868 cell059_15487) (joinPiece (m:=619) (n:=620) cell059_16107 cell059_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell059_17346 cell059_17965) (joinPiece (m:=620) (n:=620) cell059_18585 cell059_19205)))))

#print axioms cell059_ok

end GBCrowdBits.Wide
