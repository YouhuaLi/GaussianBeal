import QuartTable
namespace QuartPair
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 4000

def row52 : Row := ⟨0,1,2,4⟩
def gs52 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof52 : Complete row52 := complete (gs:=gs52) (by decide +kernel)

def row53 : Row := ⟨0,1,2,5⟩
def gs53 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof53 : Complete row53 := complete (gs:=gs53) (by decide +kernel)

def row54 : Row := ⟨0,1,2,6⟩
def gs54 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof54 : Complete row54 := complete (gs:=gs54) (by decide +kernel)

def row55 : Row := ⟨0,1,3,0⟩
def gs55 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof55 : Complete row55 := complete (gs:=gs55) (by decide +kernel)

def row56 : Row := ⟨0,1,3,1⟩
def gs56 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof56 : Complete row56 := complete (gs:=gs56) (by decide +kernel)

def row57 : Row := ⟨0,1,3,2⟩
def gs57 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof57 : Complete row57 := complete (gs:=gs57) (by decide +kernel)

def row58 : Row := ⟨0,1,3,3⟩
def gs58 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof58 : Complete row58 := complete (gs:=gs58) (by decide +kernel)

def row59 : Row := ⟨0,1,3,4⟩
def gs59 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof59 : Complete row59 := complete (gs:=gs59) (by decide +kernel)

def row60 : Row := ⟨0,1,3,5⟩
def gs60 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof60 : Complete row60 := complete (gs:=gs60) (by decide +kernel)

def row61 : Row := ⟨0,1,3,6⟩
def gs61 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof61 : Complete row61 := complete (gs:=gs61) (by decide +kernel)

def row62 : Row := ⟨0,1,4,0⟩
def gs62 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof62 : Complete row62 := complete (gs:=gs62) (by decide +kernel)

def row63 : Row := ⟨0,1,4,1⟩
def gs63 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof63 : Complete row63 := complete (gs:=gs63) (by decide +kernel)

def row64 : Row := ⟨0,1,4,2⟩
def gs64 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof64 : Complete row64 := complete (gs:=gs64) (by decide +kernel)

def row65 : Row := ⟨0,1,4,3⟩
def gs65 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof65 : Complete row65 := complete (gs:=gs65) (by decide +kernel)

def row66 : Row := ⟨0,1,4,4⟩
def gs66 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof66 : Complete row66 := complete (gs:=gs66) (by decide +kernel)

def row67 : Row := ⟨0,1,4,5⟩
def gs67 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof67 : Complete row67 := complete (gs:=gs67) (by decide +kernel)

def row68 : Row := ⟨0,1,5,0⟩
def gs68 : List Gate := [
⟨13,5,0x20b,0x140⟩,
⟨13,8,0x20b,0x140⟩,
⟨17,4,0x12013,0xb0c3⟩,
⟨17,13,0x12013,0xb0c3⟩,
⟨29,12,0x3910083,0x1e04004⟩,
⟨29,17,0x3910083,0x1e04004⟩,
⟨37,6,0x604011683,0x101601a02⟩,
⟨37,31,0x604011683,0x101601a02⟩,
⟨41,9,0x12082850413,0x4180182727⟩,
⟨41,32,0x12082850413,0x4180182727⟩,
⟨89,34,0x1a242090204308102410917,0x10100c0110e07088030080f⟩]
theorem proof68 : Complete row68 := complete (gs:=gs68) (by decide +kernel)

def row69 : Row := ⟨0,1,5,1⟩
def gs69 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof69 : Complete row69 := complete (gs:=gs69) (by decide +kernel)

def row70 : Row := ⟨0,1,5,2⟩
def gs70 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof70 : Complete row70 := complete (gs:=gs70) (by decide +kernel)

def row71 : Row := ⟨0,1,5,3⟩
def gs71 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof71 : Complete row71 := complete (gs:=gs71) (by decide +kernel)

def row72 : Row := ⟨0,1,5,4⟩
def gs72 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof72 : Complete row72 := complete (gs:=gs72) (by decide +kernel)

def row73 : Row := ⟨0,1,5,5⟩
def gs73 : List Gate := [
⟨13,5,0x20b,0x84⟩,
⟨13,8,0x20b,0x84⟩,
⟨17,4,0x12013,0x12549⟩,
⟨17,13,0x12013,0x12549⟩,
⟨29,12,0x3910083,0x1130000c⟩,
⟨29,17,0x3910083,0x1130000c⟩,
⟨37,6,0x604011683,0x24c908002⟩,
⟨37,31,0x604011683,0x24c908002⟩,
⟨41,9,0x12082850413,0x13240201267⟩,
⟨41,32,0x12082850413,0x13240201267⟩,
⟨53,23,0x2d4101101a403,0x17a00005140000⟩]
theorem proof73 : Complete row73 := complete (gs:=gs73) (by decide +kernel)

def row74 : Row := ⟨0,1,6,0⟩
def gs74 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof74 : Complete row74 := complete (gs:=gs74) (by decide +kernel)

def row75 : Row := ⟨0,1,6,1⟩
def gs75 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof75 : Complete row75 := complete (gs:=gs75) (by decide +kernel)

def row76 : Row := ⟨0,1,6,2⟩
def gs76 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof76 : Complete row76 := complete (gs:=gs76) (by decide +kernel)

def row77 : Row := ⟨0,1,6,3⟩
def gs77 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof77 : Complete row77 := complete (gs:=gs77) (by decide +kernel)

#print axioms proof77
end QuartPair
