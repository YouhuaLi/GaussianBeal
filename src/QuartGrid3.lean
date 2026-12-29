import QuartTable
namespace QuartPair
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 4000

def row78 : Row := ⟨0,1,7,0⟩
def gs78 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof78 : Complete row78 := complete (gs:=gs78) (by decide +kernel)

def row79 : Row := ⟨0,1,7,1⟩
def gs79 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof79 : Complete row79 := complete (gs:=gs79) (by decide +kernel)

def row80 : Row := ⟨0,2,1,0⟩
def gs80 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof80 : Complete row80 := complete (gs:=gs80) (by decide +kernel)

def row81 : Row := ⟨0,2,1,1⟩
def gs81 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof81 : Complete row81 := complete (gs:=gs81) (by decide +kernel)

def row82 : Row := ⟨0,2,1,2⟩
def gs82 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof82 : Complete row82 := complete (gs:=gs82) (by decide +kernel)

def row83 : Row := ⟨0,2,1,3⟩
def gs83 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof83 : Complete row83 := complete (gs:=gs83) (by decide +kernel)

def row84 : Row := ⟨0,2,1,4⟩
def gs84 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof84 : Complete row84 := complete (gs:=gs84) (by decide +kernel)

def row85 : Row := ⟨0,2,1,5⟩
def gs85 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof85 : Complete row85 := complete (gs:=gs85) (by decide +kernel)

def row86 : Row := ⟨0,2,1,6⟩
def gs86 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof86 : Complete row86 := complete (gs:=gs86) (by decide +kernel)

def row87 : Row := ⟨0,2,1,7⟩
def gs87 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof87 : Complete row87 := complete (gs:=gs87) (by decide +kernel)

def row88 : Row := ⟨0,2,2,0⟩
def gs88 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof88 : Complete row88 := complete (gs:=gs88) (by decide +kernel)

def row89 : Row := ⟨0,2,2,1⟩
def gs89 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof89 : Complete row89 := complete (gs:=gs89) (by decide +kernel)

def row90 : Row := ⟨0,2,2,2⟩
def gs90 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof90 : Complete row90 := complete (gs:=gs90) (by decide +kernel)

def row91 : Row := ⟨0,2,2,3⟩
def gs91 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof91 : Complete row91 := complete (gs:=gs91) (by decide +kernel)

def row92 : Row := ⟨0,2,2,4⟩
def gs92 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof92 : Complete row92 := complete (gs:=gs92) (by decide +kernel)

def row93 : Row := ⟨0,2,2,5⟩
def gs93 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof93 : Complete row93 := complete (gs:=gs93) (by decide +kernel)

def row94 : Row := ⟨0,2,2,6⟩
def gs94 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof94 : Complete row94 := complete (gs:=gs94) (by decide +kernel)

def row95 : Row := ⟨0,2,3,0⟩
def gs95 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof95 : Complete row95 := complete (gs:=gs95) (by decide +kernel)

def row96 : Row := ⟨0,2,3,1⟩
def gs96 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof96 : Complete row96 := complete (gs:=gs96) (by decide +kernel)

def row97 : Row := ⟨0,2,3,2⟩
def gs97 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof97 : Complete row97 := complete (gs:=gs97) (by decide +kernel)

def row98 : Row := ⟨0,2,3,3⟩
def gs98 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof98 : Complete row98 := complete (gs:=gs98) (by decide +kernel)

def row99 : Row := ⟨0,2,3,4⟩
def gs99 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof99 : Complete row99 := complete (gs:=gs99) (by decide +kernel)

def row100 : Row := ⟨0,2,3,5⟩
def gs100 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof100 : Complete row100 := complete (gs:=gs100) (by decide +kernel)

def row101 : Row := ⟨0,2,3,6⟩
def gs101 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof101 : Complete row101 := complete (gs:=gs101) (by decide +kernel)

def row102 : Row := ⟨0,2,4,0⟩
def gs102 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof102 : Complete row102 := complete (gs:=gs102) (by decide +kernel)

def row103 : Row := ⟨0,2,4,1⟩
def gs103 : List Gate := [
⟨5,2,0x3,0x0⟩]
theorem proof103 : Complete row103 := complete (gs:=gs103) (by decide +kernel)

#print axioms proof103
end QuartPair
