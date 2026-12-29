import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell000 : Entry := ⟨17,1,1,
  [ spread 5792 37 6 0xc078c8c60,
    spread 5792 37 31 0xc2024559a,
    spread 5792 61 11 0x1235e6eabb821d28,
    spread 5792 61 50 0x1e589e655e301b4a,
    spread 5792 73 27 0x98450b881480872ec8,
    spread 5792 73 46 0x1342562190c26544e0,
    spread 5792 97 22 0x1521c000027c8820195f244ea,
    spread 5792 97 75 0x50159b94c0482582a0c36482,
    spread 5792 109 33 0xa1182081aa801cc03586a68740b,
    spread 5792 109 76 0x1456c408d0c520c091610d801ce1,
    spread 5792 157 28 0x10a608408464a8682cb142a830043158aa0cd709,
    spread 5792 157 129 0xee10194928822010d20960a40e8804f31696909,
    spread 5792 421 29 0x42682361804872d083207208281400a08a044c0a087081c004444441080400ca9302822284440a70a81802a00801059242d02b14,
    spread 5792 421 392 0x14460006d080008a021520146810960810600882510c00608688a21a05280082010100c011a0a42dfa0442002cc3b5f83004944120,
    spread 5792 313 25 0x81414000cb02e110008098b31208ad74a901c09648231e9207248001122579fa2b400ecb326186,
    spread 5792 277 217 0x1067a069281264418a8184aba93319505a240ec0e44e170d0403008162041aa1618401 ], [⟨5790,5790,-2,0⟩,⟨6155,6155,363,0⟩]⟩

private theorem cell000_rules : rulesOK 5792 cell000 := by decide +kernel
private theorem cell000_0 : piece 5792 cell000 0 724 := by decide +kernel
private theorem cell000_724 : piece 5792 cell000 724 724 := by decide +kernel
private theorem cell000_1448 : piece 5792 cell000 1448 724 := by decide +kernel
private theorem cell000_2172 : piece 5792 cell000 2172 724 := by decide +kernel
private theorem cell000_2896 : piece 5792 cell000 2896 724 := by decide +kernel
private theorem cell000_3620 : piece 5792 cell000 3620 724 := by decide +kernel
private theorem cell000_4344 : piece 5792 cell000 4344 724 := by decide +kernel
private theorem cell000_5068 : piece 5792 cell000 5068 724 := by decide +kernel
private theorem cell000_5792 : piece 5792 cell000 5792 724 := by decide +kernel
private theorem cell000_6516 : piece 5792 cell000 6516 724 := by decide +kernel
private theorem cell000_7240 : piece 5792 cell000 7240 724 := by decide +kernel
private theorem cell000_7964 : piece 5792 cell000 7964 724 := by decide +kernel
private theorem cell000_8688 : piece 5792 cell000 8688 724 := by decide +kernel
private theorem cell000_9412 : piece 5792 cell000 9412 724 := by decide +kernel
private theorem cell000_10136 : piece 5792 cell000 10136 724 := by decide +kernel
private theorem cell000_10860 : piece 5792 cell000 10860 725 := by decide +kernel

theorem cell000_ok : checked radius cell000 = true :=
  boxOK (R:=5792) (by decide +kernel) cell000_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell000_0 cell000_724) (joinPiece (m:=724) (n:=724) cell000_1448 cell000_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell000_2896 cell000_3620) (joinPiece (m:=724) (n:=724) cell000_4344 cell000_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell000_5792 cell000_6516) (joinPiece (m:=724) (n:=724) cell000_7240 cell000_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell000_8688 cell000_9412) (joinPiece (m:=724) (n:=725) cell000_10136 cell000_10860))))

#print axioms cell000_ok

def cell001 : Entry := ⟨17,2,0,
  [ spread 5792 37 6 0x244b2d424,
    spread 5792 37 31 0x244b2d424,
    spread 5792 61 11 0x1000068b043ad00,
    spread 5792 61 50 0x1000068b043ad00,
    spread 5792 73 27 0x9cf4402a3816a960,
    spread 5792 73 46 0x9cf4402a3816a960,
    spread 5792 97 22 0x35a08d098927128143b98080,
    spread 5792 97 75 0x35a08d098927128143b98080,
    spread 5792 109 33 0x18491f05093b218500401a1c88e1,
    spread 5792 109 76 0x18491f05093b218500401a1c88e1,
    spread 5792 157 28 0x20c043804001b40b40e00638f25bc95a15b0c21,
    spread 5792 157 129 0x20c043804001b40b40e00638f25bc95a15b0c21,
    spread 5792 181 19 0x1030200000488024001610204000840b10462004001842,
    spread 5792 181 162 0x1030200000488024001610204000840b10462004001842,
    spread 5792 13 5 0x8a6 ], []⟩

private theorem cell001_rules : rulesOK 5792 cell001 := by decide +kernel
private theorem cell001_0 : piece 5792 cell001 0 724 := by decide +kernel
private theorem cell001_724 : piece 5792 cell001 724 724 := by decide +kernel
private theorem cell001_1448 : piece 5792 cell001 1448 724 := by decide +kernel
private theorem cell001_2172 : piece 5792 cell001 2172 724 := by decide +kernel
private theorem cell001_2896 : piece 5792 cell001 2896 724 := by decide +kernel
private theorem cell001_3620 : piece 5792 cell001 3620 724 := by decide +kernel
private theorem cell001_4344 : piece 5792 cell001 4344 724 := by decide +kernel
private theorem cell001_5068 : piece 5792 cell001 5068 724 := by decide +kernel
private theorem cell001_5792 : piece 5792 cell001 5792 724 := by decide +kernel
private theorem cell001_6516 : piece 5792 cell001 6516 724 := by decide +kernel
private theorem cell001_7240 : piece 5792 cell001 7240 724 := by decide +kernel
private theorem cell001_7964 : piece 5792 cell001 7964 724 := by decide +kernel
private theorem cell001_8688 : piece 5792 cell001 8688 724 := by decide +kernel
private theorem cell001_9412 : piece 5792 cell001 9412 724 := by decide +kernel
private theorem cell001_10136 : piece 5792 cell001 10136 724 := by decide +kernel
private theorem cell001_10860 : piece 5792 cell001 10860 725 := by decide +kernel

theorem cell001_ok : checked radius cell001 = true :=
  boxOK (R:=5792) (by decide +kernel) cell001_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell001_0 cell001_724) (joinPiece (m:=724) (n:=724) cell001_1448 cell001_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell001_2896 cell001_3620) (joinPiece (m:=724) (n:=724) cell001_4344 cell001_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell001_5792 cell001_6516) (joinPiece (m:=724) (n:=724) cell001_7240 cell001_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell001_8688 cell001_9412) (joinPiece (m:=724) (n:=725) cell001_10136 cell001_10860))))

#print axioms cell001_ok

def cell002 : Entry := ⟨17,2,1,
  [ spread 9912 37 6 0x2804dc3a1,
    spread 9912 37 31 0x11148621a6,
    spread 9912 61 11 0x327e49203c9f030,
    spread 9912 61 50 0x2adf58be78614a5,
    spread 9912 73 27 0x1a88a420569c0900e64,
    spread 9912 73 46 0x9940b0eca1a01092e0,
    spread 9912 97 22 0x30011220c72225ce8104db32,
    spread 9912 97 75 0xc464d8520234845506140437,
    spread 9912 109 33 0x12cd88b1428308000c09427bc0b8,
    spread 9912 109 76 0x4e28c926b0023810c0a50a3f6,
    spread 9912 157 28 0x5602749611bd6a05cd883000f08c008b022650,
    spread 9912 157 129 0x116c4f29f5160a600920ec05980806e844890040,
    spread 9912 241 64 0x1046506e5100c80000102dd50b02480060281804210803420103120300ba8,
    spread 9912 397 63 0x28b3a558810122010821b50608001b635337050851082498444c70a5835d9870388c230b80a93020c0a35809c256108a4c9,
    spread 9912 433 179 0x2008002f249e3460a2022240200531810c981d1c4a1a254abbc000d4a1b40008a2040680235ac105682dbd4131588fb869406d049568,
    spread 9912 241 177 0xa80089088a0204038cdc22850afa4a7149020600017a0b326e8980186018,
    spread 9912 409 266 0x122408532d93205a692152983664e04c9145d90548809aba45405d80414780348020ca09c1c02880d2b2132083098c1002c02a6 ], [⟨9921,9899,1,-7⟩]⟩

private theorem cell002_rules : rulesOK 9912 cell002 := by decide +kernel
private theorem cell002_0 : piece 9912 cell002 0 619 := by decide +kernel
private theorem cell002_619 : piece 9912 cell002 619 620 := by decide +kernel
private theorem cell002_1239 : piece 9912 cell002 1239 619 := by decide +kernel
private theorem cell002_1858 : piece 9912 cell002 1858 620 := by decide +kernel
private theorem cell002_2478 : piece 9912 cell002 2478 619 := by decide +kernel
private theorem cell002_3097 : piece 9912 cell002 3097 620 := by decide +kernel
private theorem cell002_3717 : piece 9912 cell002 3717 619 := by decide +kernel
private theorem cell002_4336 : piece 9912 cell002 4336 620 := by decide +kernel
private theorem cell002_4956 : piece 9912 cell002 4956 619 := by decide +kernel
private theorem cell002_5575 : piece 9912 cell002 5575 620 := by decide +kernel
private theorem cell002_6195 : piece 9912 cell002 6195 619 := by decide +kernel
private theorem cell002_6814 : piece 9912 cell002 6814 620 := by decide +kernel
private theorem cell002_7434 : piece 9912 cell002 7434 619 := by decide +kernel
private theorem cell002_8053 : piece 9912 cell002 8053 620 := by decide +kernel
private theorem cell002_8673 : piece 9912 cell002 8673 619 := by decide +kernel
private theorem cell002_9292 : piece 9912 cell002 9292 620 := by decide +kernel
private theorem cell002_9912 : piece 9912 cell002 9912 619 := by decide +kernel
private theorem cell002_10531 : piece 9912 cell002 10531 620 := by decide +kernel
private theorem cell002_11151 : piece 9912 cell002 11151 619 := by decide +kernel
private theorem cell002_11770 : piece 9912 cell002 11770 620 := by decide +kernel
private theorem cell002_12390 : piece 9912 cell002 12390 619 := by decide +kernel
private theorem cell002_13009 : piece 9912 cell002 13009 620 := by decide +kernel
private theorem cell002_13629 : piece 9912 cell002 13629 619 := by decide +kernel
private theorem cell002_14248 : piece 9912 cell002 14248 620 := by decide +kernel
private theorem cell002_14868 : piece 9912 cell002 14868 619 := by decide +kernel
private theorem cell002_15487 : piece 9912 cell002 15487 620 := by decide +kernel
private theorem cell002_16107 : piece 9912 cell002 16107 619 := by decide +kernel
private theorem cell002_16726 : piece 9912 cell002 16726 620 := by decide +kernel
private theorem cell002_17346 : piece 9912 cell002 17346 619 := by decide +kernel
private theorem cell002_17965 : piece 9912 cell002 17965 620 := by decide +kernel
private theorem cell002_18585 : piece 9912 cell002 18585 620 := by decide +kernel
private theorem cell002_19205 : piece 9912 cell002 19205 620 := by decide +kernel

theorem cell002_ok : checked radius cell002 = true :=
  boxOK (R:=9912) (by decide +kernel) cell002_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell002_0 cell002_619) (joinPiece (m:=619) (n:=620) cell002_1239 cell002_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell002_2478 cell002_3097) (joinPiece (m:=619) (n:=620) cell002_3717 cell002_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell002_4956 cell002_5575) (joinPiece (m:=619) (n:=620) cell002_6195 cell002_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell002_7434 cell002_8053) (joinPiece (m:=619) (n:=620) cell002_8673 cell002_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell002_9912 cell002_10531) (joinPiece (m:=619) (n:=620) cell002_11151 cell002_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell002_12390 cell002_13009) (joinPiece (m:=619) (n:=620) cell002_13629 cell002_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell002_14868 cell002_15487) (joinPiece (m:=619) (n:=620) cell002_16107 cell002_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell002_17346 cell002_17965) (joinPiece (m:=620) (n:=620) cell002_18585 cell002_19205)))))

#print axioms cell002_ok

end GBCrowdBits.Wide
