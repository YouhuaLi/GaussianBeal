import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t012 : Box := ⟨4,4,5792,
  [ test 5792 13 5 0x1294,
    test 5792 337 148 0xce4844286826455a0882d404082c2b2599c08052a8c4ef2062aaa004d619c880442110527c84bc418010,
    test 5792 337 189 0x1014a0929414b233c201c0d3b1059c050914801230445820c443034a911462d30400d97a19e9f829910,
    test 5792 397 334 0x8274aaa07386c89c768413602d40428a198964220550863084e22c25040e382c129481b32068e428648e208802000a00a37,
    test 5792 277 60 0x1605300963c0d3000023a04a0080423b80e7c14ab83ac04c722459098330921d6a4201,
    test 5792 157 129 0x11f6a13211a52854025920105152122391d00423,
    test 5792 157 28 0x1e061baa485ac00846288820c0321d0850972243,
    test 5792 109 76 0xf5128432248cc8008a001c055bb,
    test 5792 109 33 0x209415001a033204806e5e22d9d,
    test 5792 97 75 0x50159b94c0482582a0c36482,
    test 5792 97 22 0x1521c000027c8820195f244ea,
    test 5792 73 46 0x10500b87946024e8074,
    test 5792 73 27 0x4c443d50842378416,
    test 5792 61 50 0xec28d1ca23e56d6,
    test 5792 61 11 0x10b70f9f44bed30,
    test 5792 37 31 0x1200a0ead8,
    test 5792 37 6 0x10a907a430 ], [⟨5856,5728,0,-16⟩,⟨5728,5856,0,16⟩,⟨5856,5856,16,0⟩]⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_0 : check t012 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_724 : check t012 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_1448 : check t012 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_2172 : check t012 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_2896 : check t012 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_3620 : check t012 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_4344 : check t012 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_5068 : check t012 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_5792 : check t012 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_6516 : check t012 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_7240 : check t012 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_7964 : check t012 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_8688 : check t012 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_9412 : check t012 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_10136 : check t012 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t012_10860 : check t012 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t012_ok : covered t012 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t012_0 t012_724) (join (m:=724) (n:=724) t012_1448 t012_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t012_2896 t012_3620) (join (m:=724) (n:=724) t012_4344 t012_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t012_5792 t012_6516) (join (m:=724) (n:=724) t012_7240 t012_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t012_8688 t012_9412) (join (m:=724) (n:=725) t012_10136 t012_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t013 : Box := ⟨5,0,9912,
  [ test 9912 13 5 0x435,
    test 9912 421 29 0x8ac50888c700c02c8100185028c7612c6196812276a8cb120033112c8320384ab24105209001480144864f360e744e0b0a1f0752,
    test 9912 337 189 0x90562cc35228954740a0072e0d40026090f0190b6260e82004a60aaca8e60185239208c252c858248085,
    test 9912 409 143 0xb84a1c37e2210c021c0a951d290aac2440cac5559403a183010020201a21d8081851c51570010101889484e8a1d8dc606082cb,
    test 9912 457 109 0x19101281020802134a0936a9443008c413018070232818231d6880a60a5028ab08868000ed1a4132c0481f0032b8c3c93008e96d27d703243cb,
    test 9912 157 129 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 9912 157 28 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 9912 109 76 0x1080420ccc008299cba90664da18,
    test 9912 109 33 0x1080420ccc008299cba90664da18,
    test 9912 97 75 0x15c893ea601044f900000e12a,
    test 9912 97 22 0x15c893ea601044f900000e12a,
    test 9912 73 46 0x10807a54f0944143058,
    test 9912 73 27 0x10807a54f0944143058,
    test 9912 61 50 0x52e107755d9eb12,
    test 9912 61 11 0x52e107755d9eb12,
    test 9912 37 31 0x1a31429908,
    test 9912 37 6 0x1a31429908 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_0 : check t013 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_619 : check t013 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_1239 : check t013 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_1858 : check t013 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_2478 : check t013 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_3097 : check t013 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_3717 : check t013 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_4336 : check t013 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_4956 : check t013 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_5575 : check t013 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_6195 : check t013 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_6814 : check t013 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_7434 : check t013 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_8053 : check t013 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_8673 : check t013 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_9292 : check t013 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_9912 : check t013 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_10531 : check t013 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_11151 : check t013 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_11770 : check t013 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_12390 : check t013 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_13009 : check t013 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_13629 : check t013 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_14248 : check t013 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_14868 : check t013 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_15487 : check t013 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_16107 : check t013 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_16726 : check t013 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_17346 : check t013 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_17965 : check t013 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_18585 : check t013 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t013_19205 : check t013 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t013_ok : covered t013 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t013_0 t013_619) (join (m:=619) (n:=620) t013_1239 t013_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t013_2478 t013_3097) (join (m:=619) (n:=620) t013_3717 t013_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t013_4956 t013_5575) (join (m:=619) (n:=620) t013_6195 t013_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t013_7434 t013_8053) (join (m:=619) (n:=620) t013_8673 t013_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t013_9912 t013_10531) (join (m:=619) (n:=620) t013_11151 t013_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t013_12390 t013_13009) (join (m:=619) (n:=620) t013_13629 t013_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t013_14868 t013_15487) (join (m:=619) (n:=620) t013_16107 t013_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t013_17346 t013_17965) (join (m:=620) (n:=620) t013_18585 t013_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t014 : Box := ⟨5,1,5792,
  [ test 5792 13 5 0xf8,
    test 5792 409 266 0xa039e4ce48582c91613819000909720b1551a2c40209a182426418041890381215a41b4d32005f150da8a5304457444102c00c,
    test 5792 433 179 0x112326c401482298f091228407ed39918184d6a083bd313440020826c4889928224f2c92a8a00858c02110ccb88c9b408a8608003502,
    test 5792 181 19 0x31412002000200000048004436001105c9ac88000,
    test 5792 157 129 0x10913a42842e1300c10445188400d6849576181f,
    test 5792 157 28 0x1d2ba643180ca741c081c10101206eb5600a0320,
    test 5792 109 76 0x172f02418801367b0a33218290,
    test 5792 109 33 0x1830a954160407bd0908a00018f5,
    test 5792 97 75 0x171813ac0080a1007112b48ba,
    test 5792 97 22 0x1902e8c41a48405654308d15,
    test 5792 73 46 0x702419e8c44028aa07,
    test 5792 73 27 0x1462269985b30b0802,
    test 5792 61 50 0x1e589e655e301b4a,
    test 5792 61 11 0x9c20910006de0d4,
    test 5792 37 31 0x1846483491,
    test 5792 37 6 0xa1c0a023b ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_0 : check t014 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_724 : check t014 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_1448 : check t014 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_2172 : check t014 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_2896 : check t014 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_3620 : check t014 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_4344 : check t014 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_5068 : check t014 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_5792 : check t014 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_6516 : check t014 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_7240 : check t014 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_7964 : check t014 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_8688 : check t014 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_9412 : check t014 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_10136 : check t014 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t014_10860 : check t014 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t014_ok : covered t014 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t014_0 t014_724) (join (m:=724) (n:=724) t014_1448 t014_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t014_2896 t014_3620) (join (m:=724) (n:=724) t014_4344 t014_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t014_5792 t014_6516) (join (m:=724) (n:=724) t014_7240 t014_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t014_8688 t014_9412) (join (m:=724) (n:=725) t014_10136 t014_10860))))

end GBStrip
