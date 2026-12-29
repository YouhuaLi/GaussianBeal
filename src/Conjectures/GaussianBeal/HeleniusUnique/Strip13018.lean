import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t018 : Box := ⟨5,5,5792,
  [ test 5792 13 8 0x8a6,
    test 5792 241 64 0x8450341525527424220ca0031849108004101222a003590000800a403a4,
    test 5792 181 19 0xa0021c00002980004200a0e001870200021404008140,
    test 5792 157 129 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 5792 157 28 0x140625bc180c6b02635230d40010999c50a7208,
    test 5792 109 76 0xd20e0887064d04422382aa7862,
    test 5792 109 33 0x1bf142940c20710035924c51c800,
    test 5792 97 75 0x50302eb064827a85010914f,
    test 5792 97 22 0x2c24c14480dc11dc2158c481,
    test 5792 73 46 0x1063020c40971995740,
    test 5792 73 27 0x69202852a17501608e,
    test 5792 61 50 0x360f010084931,
    test 5792 61 11 0x109813014c04008d,
    test 5792 37 31 0xc078c8c60,
    test 5792 37 6 0x166a89010c ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_0 : check t018 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_724 : check t018 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_1448 : check t018 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_2172 : check t018 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_2896 : check t018 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_3620 : check t018 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_4344 : check t018 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_5068 : check t018 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_5792 : check t018 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_6516 : check t018 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_7240 : check t018 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_7964 : check t018 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_8688 : check t018 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_9412 : check t018 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_10136 : check t018 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t018_10860 : check t018 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t018_ok : covered t018 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t018_0 t018_724) (join (m:=724) (n:=724) t018_1448 t018_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t018_2896 t018_3620) (join (m:=724) (n:=724) t018_4344 t018_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t018_5792 t018_6516) (join (m:=724) (n:=724) t018_7240 t018_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t018_8688 t018_9412) (join (m:=724) (n:=725) t018_10136 t018_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t019 : Box := ⟨6,0,5792,
  [ test 5792 277 217 0xb88102061a0004833585299435a984d89a48312032d125400a31a10ad40c308370cb0,
    test 5792 229 122 0xc8a04c2b001e480acf302218208108248c181c69e23661b90001613dc,
    test 5792 229 107 0xc8a04c2b001e480acf302218208108248c181c69e23661b90001613dc,
    test 5792 349 213 0x505560a009e81928e2a691d0323b029098e1107186c10c044619024c65c50511172804c6830412303180691,
    test 5792 181 19 0x8820002834008a0b635208084061265022e8a4a8801,
    test 5792 157 129 0x460621c224c825691384416a68c144802e2032e,
    test 5792 157 28 0x460621c224c825691384416a68c144802e2032e,
    test 5792 109 76 0x86c6100206834b8f422024c1aac,
    test 5792 109 33 0x86c6100206834b8f422024c1aac,
    test 5792 97 75 0x5ba218b9488814492e814280,
    test 5792 97 22 0x5ba218b9488814492e814280,
    test 5792 73 46 0x1c41a02ba1528501258,
    test 5792 73 27 0x1c41a02ba1528501258,
    test 5792 61 50 0x14b6031ea99e469e,
    test 5792 61 11 0x14b6031ea99e469e,
    test 5792 37 31 0xf20017065,
    test 5792 37 6 0xf20017065 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_0 : check t019 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_724 : check t019 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_1448 : check t019 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_2172 : check t019 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_2896 : check t019 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_3620 : check t019 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_4344 : check t019 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_5068 : check t019 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_5792 : check t019 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_6516 : check t019 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_7240 : check t019 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_7964 : check t019 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_8688 : check t019 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_9412 : check t019 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_10136 : check t019 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t019_10860 : check t019 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t019_ok : covered t019 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t019_0 t019_724) (join (m:=724) (n:=724) t019_1448 t019_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t019_2896 t019_3620) (join (m:=724) (n:=724) t019_4344 t019_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t019_5792 t019_6516) (join (m:=724) (n:=724) t019_7240 t019_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t019_8688 t019_9412) (join (m:=724) (n:=725) t019_10136 t019_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t020 : Box := ⟨6,1,9912,
  [ test 9912 349 136 0x190c98aa8817430908c38273720d8214383c2282130c049044089140111b16c821506a69086630870c56832,
    test 9912 181 19 0x82103c0082220080f611a0086005066482b300050f01,
    test 9912 433 254 0x108051a23449aa600809712901ae412480420e042ba1410a0072418c88452731d0a10092cc44b0071e4d8265c38a58279fc0092384408,
    test 9912 181 162 0x30804c34400404900080c0800040800020808806a2008,
    test 9912 157 129 0x460621c224c825691384416a68c144802e2032e,
    test 9912 157 28 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 9912 109 76 0xe6d11e9d8048133016002a0a411,
    test 9912 109 33 0x16400380ab010bb0e0b61f808026,
    test 9912 97 75 0x4a01a06671cd4a5822018a90,
    test 9912 97 22 0x3138fe4006aa883e21440011,
    test 9912 73 46 0x110003e8a0284799949,
    test 9912 73 27 0x3d024a109c08c9b814,
    test 9912 61 50 0x1235e6eabb821d28,
    test 9912 61 11 0x480016410140b86,
    test 9912 37 31 0x10ac804d43,
    test 9912 37 6 0xc078c8c60 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_0 : check t020 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_619 : check t020 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_1239 : check t020 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_1858 : check t020 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_2478 : check t020 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_3097 : check t020 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_3717 : check t020 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_4336 : check t020 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_4956 : check t020 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_5575 : check t020 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_6195 : check t020 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_6814 : check t020 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_7434 : check t020 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_8053 : check t020 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_8673 : check t020 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_9292 : check t020 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_9912 : check t020 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_10531 : check t020 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_11151 : check t020 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_11770 : check t020 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_12390 : check t020 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_13009 : check t020 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_13629 : check t020 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_14248 : check t020 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_14868 : check t020 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_15487 : check t020 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_16107 : check t020 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_16726 : check t020 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_17346 : check t020 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_17965 : check t020 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_18585 : check t020 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t020_19205 : check t020 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t020_ok : covered t020 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t020_0 t020_619) (join (m:=619) (n:=620) t020_1239 t020_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t020_2478 t020_3097) (join (m:=619) (n:=620) t020_3717 t020_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t020_4956 t020_5575) (join (m:=619) (n:=620) t020_6195 t020_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t020_7434 t020_8053) (join (m:=619) (n:=620) t020_8673 t020_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t020_9912 t020_10531) (join (m:=619) (n:=620) t020_11151 t020_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t020_12390 t020_13009) (join (m:=619) (n:=620) t020_13629 t020_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t020_14868 t020_15487) (join (m:=619) (n:=620) t020_16107 t020_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t020_17346 t020_17965) (join (m:=620) (n:=620) t020_18585 t020_19205)))))

end GBStrip
