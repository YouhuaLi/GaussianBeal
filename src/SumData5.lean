import SumGate
namespace QuartSum
set_option maxHeartbeats 23000000
set_option maxRecDepth 60000
def row19_0_0 : Row := ⟨0x0,0x0⟩
def row19_0_1 : Row := ⟨0x294a,0x14a5294a5⟩
def row19_0_2 : Row := ⟨0x6318,0x318c6318c⟩
def row19_0_3 : Row := ⟨0x18c6,0xc6318c63⟩
def row19_0_4 : Row := ⟨0x5294,0x294a5294a⟩
def mask19_0 : Mask := ⟨5,2,0xd,0x13,0x800000001,[row19_0_0,row19_0_1,row19_0_2,row19_0_3,row19_0_4]⟩
theorem ok19_0 : valid 3 19 mask19_0 = true := by decide +kernel
def row19_1_0 : Row := ⟨0x0,0x0⟩
def row19_1_1 : Row := ⟨0x294a,0x4aa4512a9⟩
def row19_1_2 : Row := ⟨0x6318,0x188cc4663⟩
def row19_1_3 : Row := ⟨0x18c6,0x466233198⟩
def row19_1_4 : Row := ⟨0x5294,0x144aa6552⟩
def mask19_1 : Mask := ⟨5,3,0xd,0x13,0x800000001,[row19_1_0,row19_1_1,row19_1_2,row19_1_3,row19_1_4]⟩
theorem ok19_1 : valid 3 19 mask19_1 = true := by decide +kernel
def row19_2_0 : Row := ⟨0x0,0x0⟩
def row19_2_1 : Row := ⟨0xa24512,0x9054422a0945⟩
def row19_2_2 : Row := ⟨0x18c0c60,0x100c18078f00c⟩
def row19_2_3 : Row := ⟨0x3031818,0xc58068d00c18⟩
def row19_2_4 : Row := ⟨0xb405a,0xd0016a00ad40⟩
def row19_2_5 : Row := ⟨0x2289144,0x25151482a211⟩
def row19_2_6 : Row := ⟨0x1680b4,0x1a00ad4015a00⟩
def row19_2_7 : Row := ⟨0x1680b40,0xb50056a00b⟩
def row19_2_8 : Row := ⟨0x11448a2,0x1108a82515148⟩
def row19_2_9 : Row := ⟨0x2d01680,0x56a00ad0016⟩
def row19_2_10 : Row := ⟨0xc0c606,0x3060162c0346⟩
def row19_2_11 : Row := ⟨0x31818c,0x601e3c030601⟩
def row19_2_12 : Row := ⟨0x2451228,0x14520a8845412⟩
def mask19_2 : Mask := ⟨13,5,0x9e5,0x161b,0x1,[row19_2_0,row19_2_1,row19_2_2,row19_2_3,row19_2_4,row19_2_5,row19_2_6,row19_2_7,row19_2_8,row19_2_9,row19_2_10,row19_2_11,row19_2_12]⟩
theorem ok19_2 : valid 3 19 mask19_2 = true := by decide +kernel
def row23_0_0 : Row := ⟨0x0,0x0⟩
def row23_0_1 : Row := ⟨0x294a,0x14a5294a5⟩
def row23_0_2 : Row := ⟨0x6318,0x318c6318c⟩
def row23_0_3 : Row := ⟨0x18c6,0xc6318c63⟩
def row23_0_4 : Row := ⟨0x5294,0x294a5294a⟩
def mask23_0 : Mask := ⟨5,2,0xd,0x13,0x800000001,[row23_0_0,row23_0_1,row23_0_2,row23_0_3,row23_0_4]⟩
theorem ok23_0 : valid 3 23 mask23_0 = true := by decide +kernel
def row23_1_0 : Row := ⟨0x0,0x0⟩
def row23_1_1 : Row := ⟨0x294a,0x4aa4512a9⟩
def row23_1_2 : Row := ⟨0x6318,0x188cc4663⟩
def row23_1_3 : Row := ⟨0x18c6,0x466233198⟩
def row23_1_4 : Row := ⟨0x5294,0x144aa6552⟩
def mask23_1 : Mask := ⟨5,3,0xd,0x13,0x800000001,[row23_1_0,row23_1_1,row23_1_2,row23_1_3,row23_1_4]⟩
theorem ok23_1 : valid 3 23 mask23_1 = true := by decide +kernel
def row29_0_0 : Row := ⟨0x0,0x0⟩
def row29_0_1 : Row := ⟨0xc6,0x113606c⟩
def row29_0_2 : Row := ⟨0x14a,0x12524b4⟩
def row29_0_3 : Row := ⟨0x294,0x5a4949⟩
def row29_0_4 : Row := ⟨0x318,0x6c0d91⟩
def mask29_0 : Mask := ⟨5,2,0xd,0x13,0x1,[row29_0_0,row29_0_1,row29_0_2,row29_0_3,row29_0_4]⟩
theorem ok29_0 : valid 2 29 mask29_0 = true := by decide +kernel
def row29_1_0 : Row := ⟨0x0,0x0⟩
def row29_1_1 : Row := ⟨0xc6,0xc1e0d1⟩
def row29_1_2 : Row := ⟨0x14a,0x142a552⟩
def row29_1_3 : Row := ⟨0x294,0x954a85⟩
def row29_1_4 : Row := ⟨0x318,0x1160f06⟩
def mask29_1 : Mask := ⟨5,3,0xd,0x13,0x1,[row29_1_0,row29_1_1,row29_1_2,row29_1_3,row29_1_4]⟩
theorem ok29_1 : valid 2 29 mask29_1 = true := by decide +kernel
def row31_0_0 : Row := ⟨0x0,0x0⟩
def row31_0_1 : Row := ⟨0x14a,0x12524b4⟩
def row31_0_2 : Row := ⟨0x318,0x6c0d91⟩
def row31_0_3 : Row := ⟨0xc6,0x113606c⟩
def row31_0_4 : Row := ⟨0x294,0x5a4949⟩
def mask31_0 : Mask := ⟨5,2,0xd,0x13,0x1,[row31_0_0,row31_0_1,row31_0_2,row31_0_3,row31_0_4]⟩
theorem ok31_0 : valid 2 31 mask31_0 = true := by decide +kernel
def row31_1_0 : Row := ⟨0x0,0x0⟩
def row31_1_1 : Row := ⟨0x14a,0x142a552⟩
def row31_1_2 : Row := ⟨0x318,0x1160f06⟩
def row31_1_3 : Row := ⟨0xc6,0xc1e0d1⟩
def row31_1_4 : Row := ⟨0x294,0x954a85⟩
def mask31_1 : Mask := ⟨5,3,0xd,0x13,0x1,[row31_1_0,row31_1_1,row31_1_2,row31_1_3,row31_1_4]⟩
theorem ok31_1 : valid 2 31 mask31_1 = true := by decide +kernel
def row37_0_0 : Row := ⟨0x0,0x0⟩
def row37_0_1 : Row := ⟨0xc6,0x113606c⟩
def row37_0_2 : Row := ⟨0x14a,0x12524b4⟩
def row37_0_3 : Row := ⟨0x294,0x5a4949⟩
def row37_0_4 : Row := ⟨0x318,0x6c0d91⟩
def mask37_0 : Mask := ⟨5,2,0xd,0x13,0x1,[row37_0_0,row37_0_1,row37_0_2,row37_0_3,row37_0_4]⟩
theorem ok37_0 : valid 2 37 mask37_0 = true := by decide +kernel
def row37_1_0 : Row := ⟨0x0,0x0⟩
def row37_1_1 : Row := ⟨0xc6,0xc1e0d1⟩
def row37_1_2 : Row := ⟨0x14a,0x142a552⟩
def row37_1_3 : Row := ⟨0x294,0x954a85⟩
def row37_1_4 : Row := ⟨0x318,0x1160f06⟩
def mask37_1 : Mask := ⟨5,3,0xd,0x13,0x1,[row37_1_0,row37_1_1,row37_1_2,row37_1_3,row37_1_4]⟩
theorem ok37_1 : valid 2 37 mask37_1 = true := by decide +kernel
end QuartSum
