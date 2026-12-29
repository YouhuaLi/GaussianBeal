import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t108 : Box := ⟨14,8,5792,
  [ test 5792 373 104 0x6b901002489a024800009376b540c6880233432701513150d4519a8928610712b0665e0241061413da8e0318820cc,
    test 5792 313 25 0x8020661ba0916c9c2001a51a201f621011411488254b4d0c5633c8038f01d962c010b96034410,
    test 5792 241 64 0x28c2011053306a4b6a00082946c3a4c060006511c00080c5004054011485,
    test 5792 421 29 0x1205c042420983c42000103002ba0d092da040902085808109020000195891861e90b84280921100255408ce78900010062a020304,
    test 5792 157 129 0x13089c44a80812411f517088e11448211a43c684,
    test 5792 157 28 0x4139428e6642000ac312b190358c060f69180a0,
    test 5792 109 76 0x46337020600c305a1a550175015,
    test 5792 109 33 0x189234d11f380008e40273023c04,
    test 5792 97 75 0x35a08d098927128143b98080,
    test 5792 97 22 0xd1480709049888010d2ebdc,
    test 5792 73 46 0x4c8100711530039f25,
    test 5792 73 27 0x10e220113643a25d090,
    test 5792 61 50 0x10b70f9f44bed30,
    test 5792 61 11 0x18d16be0182409ed,
    test 5792 37 31 0x15922ad002,
    test 5792 37 6 0x18c4c780c ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_0 : check t108 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_724 : check t108 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_1448 : check t108 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_2172 : check t108 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_2896 : check t108 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_3620 : check t108 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_4344 : check t108 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_5068 : check t108 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_5792 : check t108 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_6516 : check t108 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_7240 : check t108 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_7964 : check t108 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_8688 : check t108 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_9412 : check t108 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_10136 : check t108 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t108_10860 : check t108 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t108_ok : covered t108 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t108_0 t108_724) (join (m:=724) (n:=724) t108_1448 t108_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t108_2896 t108_3620) (join (m:=724) (n:=724) t108_4344 t108_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t108_5792 t108_6516) (join (m:=724) (n:=724) t108_7240 t108_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t108_8688 t108_9412) (join (m:=724) (n:=725) t108_10136 t108_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t109 : Box := ⟨14,9,9912,
  [ test 9912 241 64 0x104a2d04004c48181087304c083021a8ecc72406002052042013623828970,
    test 9912 229 122 0x1584e064768a49049444daa9c008d202841a02d010040891a61a54065e,
    test 9912 421 392 0x810c00151878b4803049002541c210212525a3d0642b4c2465224446a208107792840403092215009c01024420b80800f0214491,
    test 9912 181 162 0x31412002000200000048004436001105c9ac88000,
    test 9912 157 129 0x140625bc180c6b02635230d40010999c50a7208,
    test 9912 157 28 0x4139428e6642000ac312b190358c060f69180a0,
    test 9912 109 76 0x41842c4508709287e085c451524,
    test 9912 109 33 0x72050222b600122274da509e241,
    test 9912 97 75 0xe0f01481340b28bc68101548,
    test 9912 97 22 0x2c24c14480dc11dc2158c481,
    test 9912 73 46 0x689c08742990208b7,
    test 9912 73 27 0x1100f1991222290681e,
    test 9912 61 50 0xd4168e41071ab63,
    test 9912 61 11 0x970e154000921,
    test 9912 37 31 0x1002d5126a,
    test 9912 37 6 0x983a0013d ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_0 : check t109 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_619 : check t109 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_1239 : check t109 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_1858 : check t109 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_2478 : check t109 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_3097 : check t109 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_3717 : check t109 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_4336 : check t109 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_4956 : check t109 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_5575 : check t109 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_6195 : check t109 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_6814 : check t109 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_7434 : check t109 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_8053 : check t109 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_8673 : check t109 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_9292 : check t109 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_9912 : check t109 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_10531 : check t109 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_11151 : check t109 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_11770 : check t109 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_12390 : check t109 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_13009 : check t109 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_13629 : check t109 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_14248 : check t109 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_14868 : check t109 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_15487 : check t109 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_16107 : check t109 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_16726 : check t109 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_17346 : check t109 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_17965 : check t109 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_18585 : check t109 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t109_19205 : check t109 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t109_ok : covered t109 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t109_0 t109_619) (join (m:=619) (n:=620) t109_1239 t109_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t109_2478 t109_3097) (join (m:=619) (n:=620) t109_3717 t109_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t109_4956 t109_5575) (join (m:=619) (n:=620) t109_6195 t109_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t109_7434 t109_8053) (join (m:=619) (n:=620) t109_8673 t109_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t109_9912 t109_10531) (join (m:=619) (n:=620) t109_11151 t109_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t109_12390 t109_13009) (join (m:=619) (n:=620) t109_13629 t109_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t109_14868 t109_15487) (join (m:=619) (n:=620) t109_16107 t109_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t109_17346 t109_17965) (join (m:=620) (n:=620) t109_18585 t109_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t110 : Box := ⟨15,0,9912,
  [ test 9912 181 162 0xb162495c5d22bd0cb9c1a13321b29801a09b200013a8c,
    test 9912 409 143 0x18d196aaf0e6004022d4500003a22131c0014910d04670b10a935c0a04d4181472102880370c1931269a1e220003aa5ba81888c,
    test 9912 433 254 0x406a17a1123078240983e018285502a4604d060994a4d92dc12c050341a42007444a482088464032482cd70412a90dac2e430de044a0,
    test 9912 421 29 0x1180042100043082681203a3044300a08ea404eb5844f8009054554140801012600a245603060642100c09c1880008131000412c9c,
    test 9912 157 129 0x858f09621048a21c443a2be20920405488e4432,
    test 9912 157 28 0x858f09621048a21c443a2be20920405488e4432,
    test 9912 109 76 0x2718064ced02c55330200a20b88,
    test 9912 109 33 0x2718064ced02c55330200a20b88,
    test 9912 97 75 0x15e84810004683801720fd690,
    test 9912 97 22 0x15e84810004683801720fd690,
    test 9912 73 46 0x1a88a420569c0900e64,
    test 9912 73 27 0x1a88a420569c0900e64,
    test 9912 61 50 0x22c940347801000,
    test 9912 61 11 0x22c940347801000,
    test 9912 37 31 0x3e60206c8,
    test 9912 37 6 0x3e60206c8 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_0 : check t110 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_619 : check t110 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_1239 : check t110 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_1858 : check t110 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_2478 : check t110 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_3097 : check t110 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_3717 : check t110 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_4336 : check t110 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_4956 : check t110 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_5575 : check t110 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_6195 : check t110 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_6814 : check t110 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_7434 : check t110 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_8053 : check t110 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_8673 : check t110 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_9292 : check t110 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_9912 : check t110 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_10531 : check t110 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_11151 : check t110 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_11770 : check t110 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_12390 : check t110 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_13009 : check t110 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_13629 : check t110 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_14248 : check t110 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_14868 : check t110 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_15487 : check t110 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_16107 : check t110 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_16726 : check t110 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_17346 : check t110 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_17965 : check t110 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_18585 : check t110 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t110_19205 : check t110 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t110_ok : covered t110 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t110_0 t110_619) (join (m:=619) (n:=620) t110_1239 t110_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t110_2478 t110_3097) (join (m:=619) (n:=620) t110_3717 t110_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t110_4956 t110_5575) (join (m:=619) (n:=620) t110_6195 t110_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t110_7434 t110_8053) (join (m:=619) (n:=620) t110_8673 t110_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t110_9912 t110_10531) (join (m:=619) (n:=620) t110_11151 t110_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t110_12390 t110_13009) (join (m:=619) (n:=620) t110_13629 t110_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t110_14868 t110_15487) (join (m:=619) (n:=620) t110_16107 t110_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t110_17346 t110_17965) (join (m:=620) (n:=620) t110_18585 t110_19205)))))

end GBStrip
