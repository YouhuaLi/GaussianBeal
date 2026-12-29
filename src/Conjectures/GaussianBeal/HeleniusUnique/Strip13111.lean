import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t111 : Box := ⟨15,1,5792,
  [ test 5792 13 5 0x1944,
    test 5792 181 19 0x7214681ce0489e032080840e0058a088b0d0c8e58a0da,
    test 5792 457 109 0xb0d64001119008ac0e80507a918034ac507c21303536b1507883e0c6825bc44100c99180a218849e300b885984141e16371243021051482008,
    test 5792 229 122 0x108428a10530a0109033023d40852cbf6600880c45d1584b2a1e72380,
    test 5792 421 392 0x10c12620200400091802a249080452840049080901280468420c51704402045a8449c2d10e108160ca580224094171d1e024821400,
    test 5792 157 129 0x1301401ab5d81202020e040e0b94c063099752e,
    test 5792 157 28 0x13089c44a80812411f517088e11448211a43c684,
    test 5792 109 76 0x16143235c3266200ab0381411182,
    test 5792 109 33 0x4e28c926b0023810c0a50a3f6,
    test 5792 97 75 0xc8986600f4438c0a43c8984,
    test 5792 97 22 0x114a91488381810b08e0db098,
    test 5792 73 46 0x1d24201614dc340a64,
    test 5792 73 27 0x10500b87946024e8074,
    test 5792 61 50 0x111002601841a908,
    test 5792 61 11 0x163ff6974f98523a,
    test 5792 37 31 0x309782542,
    test 5792 37 6 0x1961184a22 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_0 : check t111 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_724 : check t111 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_1448 : check t111 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_2172 : check t111 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_2896 : check t111 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_3620 : check t111 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_4344 : check t111 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_5068 : check t111 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_5792 : check t111 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_6516 : check t111 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_7240 : check t111 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_7964 : check t111 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_8688 : check t111 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_9412 : check t111 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_10136 : check t111 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t111_10860 : check t111 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t111_ok : covered t111 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t111_0 t111_724) (join (m:=724) (n:=724) t111_1448 t111_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t111_2896 t111_3620) (join (m:=724) (n:=724) t111_4344 t111_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t111_5792 t111_6516) (join (m:=724) (n:=724) t111_7240 t111_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t111_8688 t111_9412) (join (m:=724) (n:=725) t111_10136 t111_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t112 : Box := ⟨15,2,9912,
  [ test 9912 397 334 0x1c55424117487c022208149421257244524d304b81a40500028a91d46c14640404c8a172c2a51aa2b913824224e08b08c90,
    test 9912 181 19 0x48151280a869022f4e041c61d60202ce5a4033a944536,
    test 9912 421 392 0x4701310910a60efc5182004c02e7006f12180a2543454398080842e0026700112d1212011168f87124645a6c00285005a044698a2,
    test 9912 313 25 0x17504885a0a5507100cb5340141481ba2548025030ba019299e41540000e4823a2840c1c70c70ca,
    test 9912 421 29 0x12b8049f61005028d354017210004440c0c500535ce2582802480c14018b431200200a4601e4880222020a00a84508f0a00449ad44,
    test 9912 157 129 0x1e061baa485ac00846288820c0321d0850972243,
    test 9912 157 28 0x1301401ab5d81202020e040e0b94c063099752e,
    test 9912 109 76 0xd20e0887064d04422382aa7862,
    test 9912 109 33 0x172f02418801367b0a33218290,
    test 9912 97 75 0xb00a0451bc04520235aa8c26,
    test 9912 97 22 0x42aa44481e0005518c73a624,
    test 9912 73 46 0x1a087b10842af088c80,
    test 9912 73 27 0x1a55a0715008bce400,
    test 9912 61 50 0x94978814461a060,
    test 9912 61 11 0xd4168e41071ab63,
    test 9912 37 31 0x15922ad002,
    test 9912 37 6 0x440632c2b ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_0 : check t112 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_619 : check t112 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_1239 : check t112 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_1858 : check t112 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_2478 : check t112 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_3097 : check t112 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_3717 : check t112 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_4336 : check t112 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_4956 : check t112 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_5575 : check t112 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_6195 : check t112 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_6814 : check t112 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_7434 : check t112 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_8053 : check t112 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_8673 : check t112 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_9292 : check t112 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_9912 : check t112 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_10531 : check t112 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_11151 : check t112 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_11770 : check t112 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_12390 : check t112 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_13009 : check t112 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_13629 : check t112 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_14248 : check t112 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_14868 : check t112 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_15487 : check t112 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_16107 : check t112 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_16726 : check t112 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_17346 : check t112 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_17965 : check t112 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_18585 : check t112 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t112_19205 : check t112 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t112_ok : covered t112 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t112_0 t112_619) (join (m:=619) (n:=620) t112_1239 t112_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t112_2478 t112_3097) (join (m:=619) (n:=620) t112_3717 t112_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t112_4956 t112_5575) (join (m:=619) (n:=620) t112_6195 t112_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t112_7434 t112_8053) (join (m:=619) (n:=620) t112_8673 t112_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t112_9912 t112_10531) (join (m:=619) (n:=620) t112_11151 t112_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t112_12390 t112_13009) (join (m:=619) (n:=620) t112_13629 t112_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t112_14868 t112_15487) (join (m:=619) (n:=620) t112_16107 t112_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t112_17346 t112_17965) (join (m:=620) (n:=620) t112_18585 t112_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t113 : Box := ⟨15,3,5792,
  [ test 5792 13 8 0x1123,
    test 5792 241 64 0x1a958c1049ec941ae9059ed63c0d093480459940c2d9dd80a2594034c82c0,
    test 5792 457 109 0x88f9071052f05410620a9f0e80902c1f20b824b17331d504340000304880f5454d41a917584054810284330699c18d914012de203084200408,
    test 5792 181 162 0x80807804482500a858a4634850006a20022063082c021,
    test 5792 157 129 0x460621c224c825691384416a68c144802e2032e,
    test 5792 157 28 0x110802e2711212a2820126900a85296213215be3,
    test 5792 109 76 0x18601f08d1c0922a24014f4a6180,
    test 5792 109 33 0x1080420ccc008299cba90664da18,
    test 5792 97 75 0x40234e10c804a71914057343,
    test 5792 97 22 0x4a01a06671cd4a5822018a90,
    test 5792 73 46 0x5497052012051426b3,
    test 5792 73 27 0x2104828c7950ded10,
    test 5792 61 50 0x600840ca2121602,
    test 5792 61 11 0x10b70f9f44bed30,
    test 5792 37 31 0x1002d5126a,
    test 5792 37 6 0x95881b700 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_0 : check t113 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_724 : check t113 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_1448 : check t113 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_2172 : check t113 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_2896 : check t113 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_3620 : check t113 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_4344 : check t113 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_5068 : check t113 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_5792 : check t113 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_6516 : check t113 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_7240 : check t113 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_7964 : check t113 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_8688 : check t113 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_9412 : check t113 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_10136 : check t113 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t113_10860 : check t113 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t113_ok : covered t113 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t113_0 t113_724) (join (m:=724) (n:=724) t113_1448 t113_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t113_2896 t113_3620) (join (m:=724) (n:=724) t113_4344 t113_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t113_5792 t113_6516) (join (m:=724) (n:=724) t113_7240 t113_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t113_8688 t113_9412) (join (m:=724) (n:=725) t113_10136 t113_10860))))

end GBStrip
