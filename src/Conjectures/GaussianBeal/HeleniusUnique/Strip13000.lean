import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t000 : Box := ⟨1,1,5792,
  [ test 5792 181 162 0x11ccd84b3929440f1063ede80b8a5c5766f24041324500,
    test 5792 13 5 0x8a6,
    test 5792 457 348 0x182a0a888cc10990c9821551ec190c6b02625e9842f838b3c2c1060268808021502058503228f44e030d8952809474044069b080319109804d,
    test 5792 193 81 0x509d3208e1a80029b0827009280853dd2e61014d4980882c,
    test 5792 157 129 0x110802e2711212a2820126900a85296213215be3,
    test 5792 157 28 0x10913a42842e1300c10445188400d6849576181f,
    test 5792 109 76 0x46337020600c305a1a550175015,
    test 5792 109 33 0x18131100874861211011ec39fc1,
    test 5792 97 75 0x840e5811d050c48b22a5484c,
    test 5792 97 22 0x805240f2d2d971813a20142,
    test 5792 73 46 0xc211e4809112ce3230,
    test 5792 73 27 0x826811103997ac440c,
    test 5792 61 50 0x864080aa1a20440,
    test 5792 61 11 0x403609400184232,
    test 5792 37 31 0x42650a316,
    test 5792 37 6 0x52b1b54 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_0 : check t000 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_724 : check t000 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_1448 : check t000 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_2172 : check t000 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_2896 : check t000 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_3620 : check t000 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_4344 : check t000 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_5068 : check t000 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_5792 : check t000 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_6516 : check t000 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_7240 : check t000 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_7964 : check t000 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_8688 : check t000 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_9412 : check t000 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_10136 : check t000 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t000_10860 : check t000 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t000_ok : covered t000 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t000_0 t000_724) (join (m:=724) (n:=724) t000_1448 t000_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t000_2896 t000_3620) (join (m:=724) (n:=724) t000_4344 t000_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t000_5792 t000_6516) (join (m:=724) (n:=724) t000_7240 t000_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t000_8688 t000_9412) (join (m:=724) (n:=725) t000_10136 t000_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t001 : Box := ⟨2,0,5792,
  [ test 5792 13 8 0xa52,
    test 5792 433 179 0x4308180c00c80a40c4282ee0c16858c80a1fadc301289b74808072c003d1c0011590087b3fbe3194051c01c081358c1821540915085,
    test 5792 241 64 0x1c0c3a047190d10012c58ed44921ea3817101c210e9da38436050c02403a0,
    test 5792 157 129 0x10913a42842e1300c10445188400d6849576181f,
    test 5792 157 28 0x10913a42842e1300c10445188400d6849576181f,
    test 5792 109 76 0x1ce006c21a240c128c2c408da8b,
    test 5792 109 33 0x1ce006c21a240c128c2c408da8b,
    test 5792 97 75 0x12542810e41227113e04864c4,
    test 5792 97 22 0x12542810e41227113e04864c4,
    test 5792 73 46 0x103288554e000a26ae8,
    test 5792 73 27 0x103288554e000a26ae8,
    test 5792 61 50 0x8400808a0220440,
    test 5792 61 11 0x8400808a0220440,
    test 5792 37 31 0xc2024559a,
    test 5792 37 6 0xc2024559a ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_0 : check t001 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_724 : check t001 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_1448 : check t001 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_2172 : check t001 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_2896 : check t001 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_3620 : check t001 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_4344 : check t001 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_5068 : check t001 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_5792 : check t001 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_6516 : check t001 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_7240 : check t001 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_7964 : check t001 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_8688 : check t001 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_9412 : check t001 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_10136 : check t001 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t001_10860 : check t001 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t001_ok : covered t001 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t001_0 t001_724) (join (m:=724) (n:=724) t001_1448 t001_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t001_2896 t001_3620) (join (m:=724) (n:=724) t001_4344 t001_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t001_5792 t001_6516) (join (m:=724) (n:=724) t001_7240 t001_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t001_8688 t001_9412) (join (m:=724) (n:=725) t001_10136 t001_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t002 : Box := ⟨2,1,9912,
  [ test 9912 13 5 0x1944,
    test 9912 181 162 0x1810e22088cb000693a0635081e002917c61070014d080,
    test 9912 193 112 0x1002500030458708048b8ec418f02a659024908c499725aac,
    test 9912 241 177 0x1de164830060020350418062808c0b1a3244a9e544226404a42804201a2,
    test 9912 241 64 0x1c80423422305180308000448a282250050040882a9082c01201040050522,
    test 9912 157 129 0x13089c44a80812411f517088e11448211a43c684,
    test 9912 157 28 0x1301401ab5d81202020e040e0b94c063099752e,
    test 9912 109 76 0x1003984a220205d08e599e078c04,
    test 9912 109 33 0xda0d400453e015762284008063e,
    test 9912 97 75 0x186ecc01c109600ca9300380b,
    test 9912 97 22 0xaa12062080610d495e413ab0,
    test 9912 73 46 0xe2882a56e2882c8210,
    test 9912 73 27 0x1342562190c26544e0,
    test 9912 61 50 0x970e154000921,
    test 9912 61 11 0x32df48be7c3b420,
    test 9912 37 31 0x95881b700,
    test 9912 37 6 0x4a19a3281 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_0 : check t002 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_619 : check t002 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_1239 : check t002 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_1858 : check t002 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_2478 : check t002 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_3097 : check t002 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_3717 : check t002 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_4336 : check t002 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_4956 : check t002 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_5575 : check t002 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_6195 : check t002 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_6814 : check t002 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_7434 : check t002 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_8053 : check t002 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_8673 : check t002 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_9292 : check t002 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_9912 : check t002 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_10531 : check t002 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_11151 : check t002 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_11770 : check t002 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_12390 : check t002 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_13009 : check t002 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_13629 : check t002 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_14248 : check t002 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_14868 : check t002 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_15487 : check t002 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_16107 : check t002 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_16726 : check t002 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_17346 : check t002 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_17965 : check t002 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_18585 : check t002 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t002_19205 : check t002 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t002_ok : covered t002 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t002_0 t002_619) (join (m:=619) (n:=620) t002_1239 t002_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t002_2478 t002_3097) (join (m:=619) (n:=620) t002_3717 t002_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t002_4956 t002_5575) (join (m:=619) (n:=620) t002_6195 t002_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t002_7434 t002_8053) (join (m:=619) (n:=620) t002_8673 t002_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t002_9912 t002_10531) (join (m:=619) (n:=620) t002_11151 t002_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t002_12390 t002_13009) (join (m:=619) (n:=620) t002_13629 t002_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t002_14868 t002_15487) (join (m:=619) (n:=620) t002_16107 t002_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t002_17346 t002_17965) (join (m:=620) (n:=620) t002_18585 t002_19205)))))

end GBStrip
