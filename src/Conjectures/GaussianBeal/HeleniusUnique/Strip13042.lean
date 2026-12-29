import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t042 : Box := ⟨8,8,5792,
  [ test 5792 193 81 0x1008c10d014230eea9b9900c45c3484890ac422160c0e64a,
    test 5792 277 60 0x9308092478055806048ec91210d3256b645503022c0a1d1c040885e02a4098859c04b,
    test 5792 349 136 0xc834c84942541a53250058918d44a64114510a004861b018431b2017e3409f3260120248308288ab00ae61c,
    test 5792 313 288 0x8020661ba0916c9c2001a51a201f621011411488254b4d0c5633c8038f01d962c010b96034410,
    test 5792 313 25 0x1a3410019000108b7f180f4660028ec41686428482000a4038d485306a0c7042248a2aacdfcc490,
    test 5792 157 129 0x1e061baa485ac00846288820c0321d0850972243,
    test 5792 157 28 0x110802e2711212a2820126900a85296213215be3,
    test 5792 109 76 0xbc6000144242f78081a0aa54307,
    test 5792 109 33 0x1b075042820e602b59c215180025,
    test 5792 97 75 0x846d2e409b600488c919e20,
    test 5792 97 22 0x4aa02058f45340b204a03c1c,
    test 5792 73 46 0x10e220113643a25d090,
    test 5792 73 27 0x10807a54f0944143058,
    test 5792 61 50 0x6ac956ff7961f86,
    test 5792 61 11 0x1712867cba5bff1a,
    test 5792 37 31 0x1002d5126a,
    test 5792 37 6 0x1cc8660244 ], [⟨5792,5280,-32,-32⟩,⟨5280,5792,-32,32⟩]⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_0 : check t042 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_724 : check t042 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_1448 : check t042 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_2172 : check t042 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_2896 : check t042 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_3620 : check t042 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_4344 : check t042 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_5068 : check t042 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_5792 : check t042 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_6516 : check t042 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_7240 : check t042 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_7964 : check t042 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_8688 : check t042 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_9412 : check t042 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_10136 : check t042 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t042_10860 : check t042 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t042_ok : covered t042 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t042_0 t042_724) (join (m:=724) (n:=724) t042_1448 t042_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t042_2896 t042_3620) (join (m:=724) (n:=724) t042_4344 t042_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t042_5792 t042_6516) (join (m:=724) (n:=724) t042_7240 t042_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t042_8688 t042_9412) (join (m:=724) (n:=725) t042_10136 t042_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t043 : Box := ⟨9,0,9912,
  [ test 9912 181 19 0xa86113c91002242034042940b6e41e408b9d990cd6788,
    test 9912 193 81 0x1a00c8788350804c0c155249a209c81e0003b05c2c6129711,
    test 9912 397 63 0x7a1804742892592415281cb8a0463b004f31216d0540812c14009d6c0322300c1dc522498800141232c82d540d302640394,
    test 9912 349 136 0x23681ca0a1d8010230a9fed448b080a2ca4932009af3c40f0004150aca9c0071402ea00421382400d086a2c,
    test 9912 241 64 0x6438b8020110984452f2008901482e47992a14608662400b002260c36c14,
    test 9912 157 129 0x1301401ab5d81202020e040e0b94c063099752e,
    test 9912 157 28 0x1301401ab5d81202020e040e0b94c063099752e,
    test 9912 109 76 0x8a04cc52825688b902921a1e024,
    test 9912 109 33 0x8a04cc52825688b902921a1e024,
    test 9912 97 75 0x1336c8205ce91138c11220030,
    test 9912 97 22 0x1336c8205ce91138c11220030,
    test 9912 73 46 0x103d050b261408c4293,
    test 9912 73 27 0x103d050b261408c4293,
    test 9912 61 50 0x124000aa1c3a401,
    test 9912 61 11 0x124000aa1c3a401,
    test 9912 37 31 0x309782542,
    test 9912 37 6 0x309782542 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_0 : check t043 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_619 : check t043 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_1239 : check t043 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_1858 : check t043 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_2478 : check t043 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_3097 : check t043 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_3717 : check t043 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_4336 : check t043 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_4956 : check t043 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_5575 : check t043 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_6195 : check t043 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_6814 : check t043 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_7434 : check t043 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_8053 : check t043 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_8673 : check t043 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_9292 : check t043 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_9912 : check t043 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_10531 : check t043 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_11151 : check t043 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_11770 : check t043 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_12390 : check t043 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_13009 : check t043 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_13629 : check t043 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_14248 : check t043 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_14868 : check t043 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_15487 : check t043 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_16107 : check t043 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_16726 : check t043 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_17346 : check t043 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_17965 : check t043 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_18585 : check t043 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t043_19205 : check t043 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t043_ok : covered t043 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t043_0 t043_619) (join (m:=619) (n:=620) t043_1239 t043_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t043_2478 t043_3097) (join (m:=619) (n:=620) t043_3717 t043_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t043_4956 t043_5575) (join (m:=619) (n:=620) t043_6195 t043_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t043_7434 t043_8053) (join (m:=619) (n:=620) t043_8673 t043_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t043_9912 t043_10531) (join (m:=619) (n:=620) t043_11151 t043_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t043_12390 t043_13009) (join (m:=619) (n:=620) t043_13629 t043_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t043_14868 t043_15487) (join (m:=619) (n:=620) t043_16107 t043_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t043_17346 t043_17965) (join (m:=620) (n:=620) t043_18585 t043_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t044 : Box := ⟨9,1,5792,
  [ test 5792 13 5 0x4f,
    test 5792 277 60 0x1067a069281264418a8184aba93319505a240ec0e44e170d0403008162041aa1618401,
    test 5792 433 254 0xd08440228a5181082b6b2c239d48530a680d18f4170a0500009400ae530a8c228b2e112614473502c20c21d08104a28c3114ee400998,
    test 5792 409 266 0x109818828483144403a32e0c6c4898be04e88292c132c2842344726b04c1862861ac26684148a0c5a04484047040212082fce01,
    test 5792 157 129 0x140625bc180c6b02635230d40010999c50a7208,
    test 5792 157 28 0x1301401ab5d81202020e040e0b94c063099752e,
    test 5792 109 76 0x4054083a07202c61920e62d5514,
    test 5792 109 33 0xe44a4100aa91257984e94034820,
    test 5792 97 75 0x1049b0c150690480ca766a028,
    test 5792 97 22 0x71402b081536186f80903848,
    test 5792 73 46 0x102910511cc8158921e,
    test 5792 73 27 0xf01c0084c2964056cc,
    test 5792 61 50 0x88110144040084,
    test 5792 61 11 0xde4090601f5a2c7,
    test 5792 37 31 0x15922ad002,
    test 5792 37 6 0x3e60206c8 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_0 : check t044 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_724 : check t044 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_1448 : check t044 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_2172 : check t044 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_2896 : check t044 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_3620 : check t044 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_4344 : check t044 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_5068 : check t044 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_5792 : check t044 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_6516 : check t044 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_7240 : check t044 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_7964 : check t044 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_8688 : check t044 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_9412 : check t044 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_10136 : check t044 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t044_10860 : check t044 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t044_ok : covered t044 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t044_0 t044_724) (join (m:=724) (n:=724) t044_1448 t044_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t044_2896 t044_3620) (join (m:=724) (n:=724) t044_4344 t044_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t044_5792 t044_6516) (join (m:=724) (n:=724) t044_7240 t044_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t044_8688 t044_9412) (join (m:=724) (n:=725) t044_10136 t044_10860))))

end GBStrip
