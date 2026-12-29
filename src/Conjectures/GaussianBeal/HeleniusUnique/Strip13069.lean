import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t069 : Box := ⟨11,5,5792,
  [ test 5792 13 5 0xf8,
    test 5792 421 29 0x14b12c7400230b5a478600040ceb00017008c00906584821c880c08a0080d416a694a4c430369d0256d2409e18080035126d838c22,
    test 5792 229 107 0xd908b50b0254e1c5b901345081d010930219141605f08400805a0b057,
    test 5792 409 266 0x17810922b26190a40088895428dc9b4da2a6249814890325045a99400400808c2108543ca0c82d91008d20a289d44074758d181,
    test 5792 157 129 0x10913a42842e1300c10445188400d6849576181f,
    test 5792 157 28 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 5792 109 76 0x2a888486600802970209313c7c7,
    test 5792 109 33 0x104b00a5c867a9225540209489c,
    test 5792 97 75 0x8c98481f22391209c2050a92,
    test 5792 97 22 0xaa12062080610d495e413ab0,
    test 5792 73 46 0x1815450088c5e609039,
    test 5792 73 27 0x147811a48004962078b,
    test 5792 61 50 0x480016410140b86,
    test 5792 61 11 0x52e107755d9eb12,
    test 5792 37 31 0x8901984ce,
    test 5792 37 6 0x3b6046a4 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_0 : check t069 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_724 : check t069 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_1448 : check t069 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_2172 : check t069 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_2896 : check t069 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_3620 : check t069 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_4344 : check t069 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_5068 : check t069 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_5792 : check t069 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_6516 : check t069 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_7240 : check t069 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_7964 : check t069 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_8688 : check t069 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_9412 : check t069 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_10136 : check t069 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t069_10860 : check t069 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t069_ok : covered t069 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t069_0 t069_724) (join (m:=724) (n:=724) t069_1448 t069_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t069_2896 t069_3620) (join (m:=724) (n:=724) t069_4344 t069_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t069_5792 t069_6516) (join (m:=724) (n:=724) t069_7240 t069_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t069_8688 t069_9412) (join (m:=724) (n:=725) t069_10136 t069_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t070 : Box := ⟨11,6,9912,
  [ test 9912 181 162 0x11c00ca966388436284bc8a101701c0b0366014b044102,
    test 9912 193 112 0x411080079134cf38446c4100115cc31e808621a982b280c5,
    test 9912 373 104 0x12209442b29861008040901aead144072a5c8a3bf82212e38980400e18c8700101461806291b915341784644702c1,
    test 9912 241 64 0xdc245109f8008268128380a01b1a4840208506d9214406d04a540991c89,
    test 9912 181 19 0x885b44493601888bc350500f0013064003310860801,
    test 9912 157 129 0x1a60a047205190ac3404c80b0d42628138814197,
    test 9912 157 28 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 9912 109 76 0x80c781e669c42e8101114867002,
    test 9912 109 33 0x901e16125027445a90528cc8144,
    test 9912 97 75 0x357209ea4ac2180411812154,
    test 9912 97 22 0x40234e10c804a71914057343,
    test 9912 73 46 0x6830a08a43ca978042,
    test 9912 73 27 0x4884b2125e19c41089,
    test 9912 61 50 0x14b6031ea99e469e,
    test 9912 61 11 0x9c20910006de0d4,
    test 9912 37 31 0xc078c8c60,
    test 9912 37 6 0x150d318089 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_0 : check t070 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_619 : check t070 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_1239 : check t070 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_1858 : check t070 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_2478 : check t070 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_3097 : check t070 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_3717 : check t070 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_4336 : check t070 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_4956 : check t070 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_5575 : check t070 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_6195 : check t070 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_6814 : check t070 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_7434 : check t070 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_8053 : check t070 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_8673 : check t070 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_9292 : check t070 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_9912 : check t070 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_10531 : check t070 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_11151 : check t070 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_11770 : check t070 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_12390 : check t070 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_13009 : check t070 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_13629 : check t070 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_14248 : check t070 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_14868 : check t070 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_15487 : check t070 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_16107 : check t070 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_16726 : check t070 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_17346 : check t070 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_17965 : check t070 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_18585 : check t070 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t070_19205 : check t070 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t070_ok : covered t070 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t070_0 t070_619) (join (m:=619) (n:=620) t070_1239 t070_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t070_2478 t070_3097) (join (m:=619) (n:=620) t070_3717 t070_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t070_4956 t070_5575) (join (m:=619) (n:=620) t070_6195 t070_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t070_7434 t070_8053) (join (m:=619) (n:=620) t070_8673 t070_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t070_9912 t070_10531) (join (m:=619) (n:=620) t070_11151 t070_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t070_12390 t070_13009) (join (m:=619) (n:=620) t070_13629 t070_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t070_14868 t070_15487) (join (m:=619) (n:=620) t070_16107 t070_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t070_17346 t070_17965) (join (m:=620) (n:=620) t070_18585 t070_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t071 : Box := ⟨11,7,5792,
  [ test 5792 181 162 0x567000183340f902a200901621b9800ef01804e0102d1,
    test 5792 349 213 0x211701b22b2269010864c3f1003012201e6e2c0bb44223a6c45ca29249288004401e0458422606484e2228e,
    test 5792 337 148 0x114074d98875a1c141842c80804b4458444665000ffe2100a2246146c8810981624a90169cf0912500025,
    test 5792 421 392 0x4081906cd48c834c20c1a15c000248211423e0401036102038a801e31182020502a111090a44022a8a0d600624304e02d402c0970,
    test 5792 241 177 0x4009c000820000005f830040d1842258320226012720202482294826800,
    test 5792 157 129 0x1e061baa485ac00846288820c0321d0850972243,
    test 5792 157 28 0x858f09621048a21c443a2be20920405488e4432,
    test 5792 109 76 0x1456c408d0c520c091610d801ce1,
    test 5792 109 33 0xa2aad19c12618d013817040a808,
    test 5792 97 75 0x10b3a80a26394804c21cb1009,
    test 5792 97 22 0xb00a0451bc04520235aa8c26,
    test 5792 73 46 0x10043433686659118a0,
    test 5792 73 27 0x59864ab08331213a,
    test 5792 61 50 0x1235e6eabb821d28,
    test 5792 61 11 0x2adf58be78614a5,
    test 5792 37 31 0xf20017065,
    test 5792 37 6 0x11148621a6 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_0 : check t071 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_724 : check t071 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_1448 : check t071 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_2172 : check t071 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_2896 : check t071 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_3620 : check t071 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_4344 : check t071 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_5068 : check t071 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_5792 : check t071 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_6516 : check t071 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_7240 : check t071 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_7964 : check t071 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_8688 : check t071 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_9412 : check t071 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_10136 : check t071 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t071_10860 : check t071 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t071_ok : covered t071 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t071_0 t071_724) (join (m:=724) (n:=724) t071_1448 t071_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t071_2896 t071_3620) (join (m:=724) (n:=724) t071_4344 t071_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t071_5792 t071_6516) (join (m:=724) (n:=724) t071_7240 t071_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t071_8688 t071_9412) (join (m:=724) (n:=725) t071_10136 t071_10860))))

end GBStrip
