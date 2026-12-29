import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t075 : Box := ⟨11,11,5792,
  [ test 5792 229 107 0x89ce3240531e813c0a0028c90836601c540241030360d34c12043c3c5,
    test 5792 193 81 0x4324f010406b00f47a0a08b19105009e802f488b9e002452,
    test 5792 277 60 0x1b4a4689820a4c682270015bf0091b0302021a3c0143128c25ef212a01b04024b0a210,
    test 5792 157 129 0x4139428e6642000ac312b190358c060f69180a0,
    test 5792 157 28 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 5792 109 76 0x6194bca009151240e2c43e0186,
    test 5792 109 33 0x1131ad0f0004a082c6a6884562c0,
    test 5792 97 75 0x6436c1c43420607044a254a2,
    test 5792 97 22 0x42aa44481e0005518c73a624,
    test 5792 73 46 0x1c41a02ba1528501258,
    test 5792 73 27 0x1063020c40971995740,
    test 5792 61 50 0x403609400184232,
    test 5792 61 11 0x88116154040984,
    test 5792 37 31 0x1cc8660244,
    test 5792 37 6 0x15922ad002 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_0 : check t075 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_724 : check t075 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_1448 : check t075 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_2172 : check t075 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_2896 : check t075 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_3620 : check t075 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_4344 : check t075 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_5068 : check t075 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_5792 : check t075 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_6516 : check t075 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_7240 : check t075 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_7964 : check t075 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_8688 : check t075 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_9412 : check t075 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_10136 : check t075 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t075_10860 : check t075 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t075_ok : covered t075 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t075_0 t075_724) (join (m:=724) (n:=724) t075_1448 t075_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t075_2896 t075_3620) (join (m:=724) (n:=724) t075_4344 t075_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t075_5792 t075_6516) (join (m:=724) (n:=724) t075_7240 t075_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t075_8688 t075_9412) (join (m:=724) (n:=725) t075_10136 t075_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t076 : Box := ⟨12,0,5792,
  [ test 5792 13 5 0x1c81,
    test 5792 181 162 0x4218020909780308ab4310140f0c058ec1563040408d2,
    test 5792 277 60 0x8328d0548c580221bd00f0c0110501652026980988e0050aad841b0141ba58492cf6,
    test 5792 241 64 0x401920a3c8203204902820101d14402010883120061042881c8014e80000,
    test 5792 157 129 0x4139428e6642000ac312b190358c060f69180a0,
    test 5792 157 28 0x4139428e6642000ac312b190358c060f69180a0,
    test 5792 109 76 0x109401c98402543e2451b9310132,
    test 5792 109 33 0x109401c98402543e2451b9310132,
    test 5792 97 75 0x67b0c4285891b4b405010403,
    test 5792 97 22 0x67b0c4285891b4b405010403,
    test 5792 73 46 0x9940b0eca1a01092e0,
    test 5792 73 27 0x9940b0eca1a01092e0,
    test 5792 61 50 0x403609400184232,
    test 5792 61 11 0x403609400184232,
    test 5792 37 31 0xc078c8c60,
    test 5792 37 6 0xc078c8c60 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_0 : check t076 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_724 : check t076 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_1448 : check t076 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_2172 : check t076 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_2896 : check t076 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_3620 : check t076 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_4344 : check t076 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_5068 : check t076 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_5792 : check t076 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_6516 : check t076 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_7240 : check t076 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_7964 : check t076 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_8688 : check t076 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_9412 : check t076 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_10136 : check t076 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t076_10860 : check t076 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t076_ok : covered t076 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t076_0 t076_724) (join (m:=724) (n:=724) t076_1448 t076_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t076_2896 t076_3620) (join (m:=724) (n:=724) t076_4344 t076_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t076_5792 t076_6516) (join (m:=724) (n:=724) t076_7240 t076_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t076_8688 t076_9412) (join (m:=724) (n:=725) t076_10136 t076_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t077 : Box := ⟨12,1,9912,
  [ test 9912 229 107 0x18804500082a4563cf208745505960125896118941422893e30008db0c,
    test 9912 241 64 0x101204844049cc0e842a3c562c10800030111802c02e6b00000142180e325,
    test 9912 421 392 0xa7100143815a3013b34b440044190054c10063254c0ac020822332032a0c16064438e04cd211a4500130148150081288028018090,
    test 9912 241 177 0x7218200a211210d05205c0010040205014150c808401100183004b408246,
    test 9912 157 129 0x11f6a13211a52854025920105152122391d00423,
    test 9912 157 28 0x4139428e6642000ac312b190358c060f69180a0,
    test 9912 109 76 0x13b5c1c230d44910022732480c20,
    test 9912 109 33 0x18f8f2324103a500401984844551,
    test 9912 97 75 0x4aa02058f45340b204a03c1c,
    test 9912 97 22 0x12f31122901c0e84008818b27,
    test 9912 73 46 0x99c0240e5a81094456,
    test 9912 73 27 0x4c443d50842378416,
    test 9912 61 50 0xc40080ca0320643,
    test 9912 61 11 0x129087000a04108d,
    test 9912 37 31 0xf20017065,
    test 9912 37 6 0x8901984ce ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_0 : check t077 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_619 : check t077 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_1239 : check t077 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_1858 : check t077 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_2478 : check t077 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_3097 : check t077 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_3717 : check t077 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_4336 : check t077 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_4956 : check t077 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_5575 : check t077 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_6195 : check t077 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_6814 : check t077 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_7434 : check t077 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_8053 : check t077 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_8673 : check t077 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_9292 : check t077 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_9912 : check t077 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_10531 : check t077 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_11151 : check t077 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_11770 : check t077 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_12390 : check t077 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_13009 : check t077 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_13629 : check t077 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_14248 : check t077 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_14868 : check t077 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_15487 : check t077 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_16107 : check t077 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_16726 : check t077 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_17346 : check t077 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_17965 : check t077 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_18585 : check t077 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t077_19205 : check t077 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t077_ok : covered t077 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t077_0 t077_619) (join (m:=619) (n:=620) t077_1239 t077_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t077_2478 t077_3097) (join (m:=619) (n:=620) t077_3717 t077_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t077_4956 t077_5575) (join (m:=619) (n:=620) t077_6195 t077_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t077_7434 t077_8053) (join (m:=619) (n:=620) t077_8673 t077_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t077_9912 t077_10531) (join (m:=619) (n:=620) t077_11151 t077_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t077_12390 t077_13009) (join (m:=619) (n:=620) t077_13629 t077_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t077_14868 t077_15487) (join (m:=619) (n:=620) t077_16107 t077_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t077_17346 t077_17965) (join (m:=620) (n:=620) t077_18585 t077_19205)))))

end GBStrip
