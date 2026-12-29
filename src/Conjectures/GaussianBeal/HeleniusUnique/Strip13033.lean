import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t033 : Box := ⟨7,7,5792,
  [ test 5792 229 107 0xbec0fc902714ca728260144527e000399011c44818c0008020c571528,
    test 5792 13 5 0x7c0,
    test 5792 409 266 0x92208d031c27c687d9100080d1b416420a43ead02bc6501076bc0063516002142277836a0785a4a0210063108808a04278088,
    test 5792 277 60 0x1d02059f51ea0c2121228383522c204a058008c103e87a007c5002c0468907057d08c0,
    test 5792 157 129 0x1e061baa485ac00846288820c0321d0850972243,
    test 5792 157 28 0x110802e2711212a2820126900a85296213215be3,
    test 5792 109 76 0xd560c90110bc74b058100218d84,
    test 5792 109 33 0x10119904e043c21cbf0d800350a,
    test 5792 97 75 0x10034743009e1a61500ce084d,
    test 5792 97 22 0x10048183d840972286bb10125,
    test 5792 73 46 0xcda809a50c8400e03c,
    test 5792 73 27 0x22dec2a78c50482100,
    test 5792 61 50 0x970e154000921,
    test 5792 61 11 0x129087000a04108d,
    test 5792 37 31 0xc2024559a,
    test 5792 37 6 0xc078c8c60 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_0 : check t033 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_724 : check t033 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_1448 : check t033 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_2172 : check t033 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_2896 : check t033 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_3620 : check t033 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_4344 : check t033 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_5068 : check t033 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_5792 : check t033 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_6516 : check t033 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_7240 : check t033 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_7964 : check t033 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_8688 : check t033 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_9412 : check t033 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_10136 : check t033 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t033_10860 : check t033 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t033_ok : covered t033 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t033_0 t033_724) (join (m:=724) (n:=724) t033_1448 t033_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t033_2896 t033_3620) (join (m:=724) (n:=724) t033_4344 t033_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t033_5792 t033_6516) (join (m:=724) (n:=724) t033_7240 t033_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t033_8688 t033_9412) (join (m:=724) (n:=725) t033_10136 t033_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t034 : Box := ⟨8,0,5792,
  [ test 5792 13 5 0xb09,
    test 5792 373 269 0x378140d09d670012f840b181401710340d82084011281e08325cce420524048013b6de2d982960186686324814601,
    test 5792 229 122 0x1a422080d090ad08142862370f8921a836444e0d23251110205851a04d,
    test 5792 193 81 0x131000800b8011ce59919877c8998c1038e143c208804a08d,
    test 5792 181 19 0x226122003820240a0a00100ca6a82046588870e05a649,
    test 5792 157 129 0x1e061baa485ac00846288820c0321d0850972243,
    test 5792 157 28 0x1e061baa485ac00846288820c0321d0850972243,
    test 5792 109 76 0x4ac2415985164312269f4041009,
    test 5792 109 33 0x4ac2415985164312269f4041009,
    test 5792 97 75 0x1ca242028579049835d030281,
    test 5792 97 22 0x1ca242028579049835d030281,
    test 5792 73 46 0x12b6010023c8042a1e7,
    test 5792 73 27 0x12b6010023c8042a1e7,
    test 5792 61 50 0x1a5bfe914e285079,
    test 5792 61 11 0x1a5bfe914e285079,
    test 5792 37 31 0x4a19a3281,
    test 5792 37 6 0x4a19a3281 ], [⟨5792,5792,0,0⟩,⟨6048,5792,32,0⟩]⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_0 : check t034 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_724 : check t034 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_1448 : check t034 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_2172 : check t034 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_2896 : check t034 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_3620 : check t034 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_4344 : check t034 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_5068 : check t034 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_5792 : check t034 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_6516 : check t034 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_7240 : check t034 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_7964 : check t034 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_8688 : check t034 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_9412 : check t034 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_10136 : check t034 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t034_10860 : check t034 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t034_ok : covered t034 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t034_0 t034_724) (join (m:=724) (n:=724) t034_1448 t034_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t034_2896 t034_3620) (join (m:=724) (n:=724) t034_4344 t034_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t034_5792 t034_6516) (join (m:=724) (n:=724) t034_7240 t034_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t034_8688 t034_9412) (join (m:=724) (n:=725) t034_10136 t034_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t035 : Box := ⟨8,1,9912,
  [ test 9912 229 122 0x411e1c0e03021a46192273745001ac20510b7b03134746108052244c0,
    test 9912 313 288 0x14c38c38e0c085171049c0000aa09e652601743029004a917604a0a00b2b4c02382a941684482ba,
    test 9912 241 177 0x5324e65e4c8eb6b4215f3302201902133318911f50d6659e824c29009120,
    test 9912 181 19 0x1431212000de0994c88000077071a02190400314841055,
    test 9912 421 392 0x52a420364c003011181c8d201040614424035400a422fd42a100032058c8041486202243c8018982002c22023083044c192393378,
    test 9912 157 129 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 9912 157 28 0x1d2ba643180ca741c081c10101206eb5600a0320,
    test 9912 109 76 0x6194bca009151240e2c43e0186,
    test 9912 109 33 0x4201248801cdc11540e24516979,
    test 9912 97 75 0x101d90d0c90560d1094c07214,
    test 9912 97 22 0x1b080a182a884b101286c988d,
    test 9912 73 46 0x59864ab08331213a,
    test 9912 73 27 0x1e0582511122663c022,
    test 9912 61 50 0x40160e410100b23,
    test 9912 61 11 0x187e1a7bfdaa4d58,
    test 9912 37 31 0xc2024559a,
    test 9912 37 6 0x170ec8051 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_0 : check t035 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_619 : check t035 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_1239 : check t035 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_1858 : check t035 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_2478 : check t035 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_3097 : check t035 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_3717 : check t035 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_4336 : check t035 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_4956 : check t035 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_5575 : check t035 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_6195 : check t035 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_6814 : check t035 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_7434 : check t035 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_8053 : check t035 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_8673 : check t035 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_9292 : check t035 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_9912 : check t035 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_10531 : check t035 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_11151 : check t035 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_11770 : check t035 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_12390 : check t035 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_13009 : check t035 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_13629 : check t035 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_14248 : check t035 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_14868 : check t035 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_15487 : check t035 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_16107 : check t035 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_16726 : check t035 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_17346 : check t035 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_17965 : check t035 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_18585 : check t035 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t035_19205 : check t035 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t035_ok : covered t035 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t035_0 t035_619) (join (m:=619) (n:=620) t035_1239 t035_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t035_2478 t035_3097) (join (m:=619) (n:=620) t035_3717 t035_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t035_4956 t035_5575) (join (m:=619) (n:=620) t035_6195 t035_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t035_7434 t035_8053) (join (m:=619) (n:=620) t035_8673 t035_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t035_9912 t035_10531) (join (m:=619) (n:=620) t035_11151 t035_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t035_12390 t035_13009) (join (m:=619) (n:=620) t035_13629 t035_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t035_14868 t035_15487) (join (m:=619) (n:=620) t035_16107 t035_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t035_17346 t035_17965) (join (m:=620) (n:=620) t035_18585 t035_19205)))))

end GBStrip
