import QuartTable
namespace QuartPair
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 4000

def row234 : Row := ⟨2,2,3,0⟩
def gs234 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof234 : Complete row234 := complete (gs:=gs234) (by decide +kernel)

def row235 : Row := ⟨2,2,3,1⟩
def gs235 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof235 : Complete row235 := complete (gs:=gs235) (by decide +kernel)

def row236 : Row := ⟨2,2,3,2⟩
def gs236 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof236 : Complete row236 := complete (gs:=gs236) (by decide +kernel)

def row237 : Row := ⟨2,3,1,0⟩
def gs237 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof237 : Complete row237 := complete (gs:=gs237) (by decide +kernel)

def row238 : Row := ⟨2,3,1,1⟩
def gs238 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof238 : Complete row238 := complete (gs:=gs238) (by decide +kernel)

def row239 : Row := ⟨2,3,1,2⟩
def gs239 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof239 : Complete row239 := complete (gs:=gs239) (by decide +kernel)

def row240 : Row := ⟨2,3,1,3⟩
def gs240 : List Gate := [
⟨13,5,0x20b,0x108⟩,
⟨13,8,0x20b,0x140⟩,
⟨17,4,0x12013,0x10008⟩,
⟨17,13,0x12013,0x71c⟩,
⟨29,12,0x3910083,0x1243003⟩,
⟨29,17,0x3910083,0x2094820⟩,
⟨37,6,0x604011683,0x1000004120⟩,
⟨37,31,0x604011683,0x1c3890247⟩,
⟨41,9,0x12082850413,0x1122651114c⟩,
⟨41,32,0x12082850413,0x1005134cb22⟩]
theorem proof240 : Complete row240 := complete (gs:=gs240) (by decide +kernel)

def row241 : Row := ⟨2,3,2,0⟩
def gs241 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof241 : Complete row241 := complete (gs:=gs241) (by decide +kernel)

def row242 : Row := ⟨2,3,2,1⟩
def gs242 : List Gate := [
⟨13,5,0x20b,0xa00⟩,
⟨13,8,0x20b,0x820⟩,
⟨17,4,0x12013,0x3000⟩,
⟨17,13,0x12013,0x19144⟩,
⟨29,12,0x3910083,0x4800495⟩,
⟨29,17,0x3910083,0x20a0842⟩,
⟨37,6,0x604011683,0x810008100⟩,
⟨37,31,0x604011683,0x2a0d60a89⟩,
⟨41,9,0x12082850413,0xf1c018c01c⟩,
⟨41,32,0x12082850413,0x9c98032720⟩]
theorem proof242 : Complete row242 := complete (gs:=gs242) (by decide +kernel)

def row243 : Row := ⟨2,3,2,2⟩
def gs243 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof243 : Complete row243 := complete (gs:=gs243) (by decide +kernel)

def row244 : Row := ⟨2,3,2,3⟩
def gs244 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof244 : Complete row244 := complete (gs:=gs244) (by decide +kernel)

def row245 : Row := ⟨2,3,3,0⟩
def gs245 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof245 : Complete row245 := complete (gs:=gs245) (by decide +kernel)

def row246 : Row := ⟨2,3,3,1⟩
def gs246 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof246 : Complete row246 := complete (gs:=gs246) (by decide +kernel)

def row247 : Row := ⟨2,3,3,2⟩
def gs247 : List Gate := [
⟨5,3,0x3,0x0⟩]
theorem proof247 : Complete row247 := complete (gs:=gs247) (by decide +kernel)

def row248 : Row := ⟨3,0,1,0⟩
def gs248 : List Gate := [
⟨13,5,0x20b,0x500⟩,
⟨13,8,0x20b,0x500⟩,
⟨17,4,0x12013,0x60⟩,
⟨17,13,0x12013,0x60⟩,
⟨29,12,0x3910083,0xa208a⟩,
⟨29,17,0x3910083,0xa208a⟩,
⟨37,6,0x604011683,0x220044⟩,
⟨37,31,0x604011683,0x220044⟩,
⟨41,9,0x12082850413,0x4200ff0042⟩]
theorem proof248 : Complete row248 := complete (gs:=gs248) (by decide +kernel)

def row249 : Row := ⟨3,0,1,1⟩
def gs249 : List Gate := [
⟨13,5,0x20b,0x1080⟩,
⟨13,8,0x20b,0x1080⟩,
⟨17,4,0x12013,0x4400⟩,
⟨17,13,0x12013,0x4400⟩,
⟨29,12,0x3910083,0x20a0842⟩,
⟨29,17,0x3910083,0x20a0842⟩,
⟨37,6,0x604011683,0x28002040⟩,
⟨37,31,0x604011683,0x28002040⟩,
⟨41,9,0x12082850413,0xa980065444⟩,
⟨41,32,0x12082850413,0xa980065444⟩,
⟨53,23,0x2d4101101a403,0x1c0110072a6654⟩]
theorem proof249 : Complete row249 := complete (gs:=gs249) (by decide +kernel)

def row250 : Row := ⟨3,0,2,0⟩
def gs250 : List Gate := [
⟨13,5,0x20b,0x810⟩,
⟨13,8,0x20b,0x810⟩,
⟨17,4,0x12013,0x1800⟩,
⟨17,13,0x12013,0x1800⟩,
⟨29,12,0x3910083,0x2094820⟩,
⟨29,17,0x3910083,0x2094820⟩,
⟨37,6,0x604011683,0x100402008⟩,
⟨37,31,0x604011683,0x100402008⟩,
⟨41,9,0x12082850413,0x11605034502⟩]
theorem proof250 : Complete row250 := complete (gs:=gs250) (by decide +kernel)

def row251 : Row := ⟨3,1,1,0⟩
def gs251 : List Gate := [
⟨13,5,0x20b,0x82⟩,
⟨13,8,0x20b,0x82⟩,
⟨17,4,0x12013,0x1800⟩,
⟨17,13,0x12013,0x1800⟩,
⟨29,12,0x3910083,0x888303⟩,
⟨29,17,0x3910083,0x888303⟩,
⟨37,6,0x604011683,0x236c4280a⟩,
⟨37,31,0x604011683,0x236c4280a⟩,
⟨41,9,0x12082850413,0x10803fc0108⟩,
⟨41,32,0x12082850413,0x10803fc0108⟩,
⟨53,23,0x2d4101101a403,0x6026c80c00000⟩]
theorem proof251 : Complete row251 := complete (gs:=gs251) (by decide +kernel)

def row252 : Row := ⟨3,1,1,1⟩
def gs252 : List Gate := [
⟨13,5,0x20b,0xa00⟩,
⟨13,8,0x20b,0xa00⟩,
⟨17,4,0x12013,0x88⟩,
⟨17,13,0x12013,0x88⟩,
⟨29,12,0x3910083,0xf400801⟩,
⟨29,17,0x3910083,0xf400801⟩,
⟨37,6,0x604011683,0x1342c90884⟩,
⟨37,31,0x604011683,0x1342c90884⟩,
⟨41,9,0x12082850413,0x88a9800654⟩,
⟨41,32,0x12082850413,0x88a9800654⟩,
⟨53,23,0x2d4101101a403,0x10008008d5880⟩]
theorem proof252 : Complete row252 := complete (gs:=gs252) (by decide +kernel)

def row253 : Row := ⟨3,1,2,0⟩
def gs253 : List Gate := [
⟨13,5,0x20b,0x108⟩,
⟨13,8,0x20b,0x108⟩,
⟨17,4,0x12013,0x60⟩,
⟨17,13,0x12013,0x60⟩,
⟨29,12,0x3910083,0x10115101⟩,
⟨29,17,0x3910083,0x10115101⟩,
⟨37,6,0x604011683,0x870990e10⟩,
⟨37,31,0x604011683,0x870990e10⟩,
⟨41,9,0x12082850413,0x1028b0281a2⟩,
⟨41,32,0x12082850413,0x1028b0281a2⟩]
theorem proof253 : Complete row253 := complete (gs:=gs253) (by decide +kernel)

def row254 : Row := ⟨3,2,1,0⟩
def gs254 : List Gate := [
⟨13,5,0x20b,0x164d⟩,
⟨13,8,0x20b,0x140⟩,
⟨17,4,0x12013,0x88⟩,
⟨17,13,0x12013,0x4400⟩,
⟨29,12,0x3910083,0x19002628⟩,
⟨29,17,0x3910083,0x8806d80⟩,
⟨37,6,0x604011683,0x10e5060a7⟩,
⟨37,31,0x604011683,0x290094088⟩,
⟨41,9,0x12082850413,0x7c0a48125⟩,
⟨41,32,0x12082850413,0x9204940f81⟩,
⟨53,23,0x2d4101101a403,0xad52300100189⟩]
theorem proof254 : Complete row254 := complete (gs:=gs254) (by decide +kernel)

def row255 : Row := ⟨3,2,1,1⟩
def gs255 : List Gate := [
⟨13,5,0x20b,0x103f⟩,
⟨13,8,0x20b,0x84⟩,
⟨17,4,0x12013,0x60⟩,
⟨17,13,0x12013,0x1800⟩,
⟨29,12,0x3910083,0x560350⟩,
⟨29,17,0x3910083,0x5044146⟩,
⟨37,6,0x604011683,0x2a0d60a89⟩,
⟨37,31,0x604011683,0x1803050600⟩,
⟨41,9,0x12082850413,0x19390600609⟩,
⟨41,32,0x12082850413,0x4180182727⟩,
⟨53,23,0x2d4101101a403,0x1012109f210901⟩]
theorem proof255 : Complete row255 := complete (gs:=gs255) (by decide +kernel)

def row256 : Row := ⟨3,2,2,0⟩
def gs256 : List Gate := [
⟨13,5,0x20b,0x673⟩,
⟨13,8,0x20b,0x820⟩,
⟨17,4,0x12013,0x4400⟩,
⟨17,13,0x12013,0x88⟩,
⟨29,12,0x3910083,0x1448a0a0⟩,
⟨29,17,0x3910083,0x6309024⟩,
⟨37,6,0x604011683,0x1c3890247⟩,
⟨37,31,0x604011683,0x400008d16⟩,
⟨41,9,0x12082850413,0x19920100933⟩,
⟨41,32,0x12082850413,0x13240201267⟩,
⟨53,23,0x2d4101101a403,0x9841800608655⟩]
theorem proof256 : Complete row256 := complete (gs:=gs256) (by decide +kernel)

def row257 : Row := ⟨3,3,1,0⟩
def gs257 : List Gate := [
⟨13,5,0x20b,0x140⟩,
⟨13,8,0x20b,0x164d⟩,
⟨17,4,0x12013,0x4400⟩,
⟨17,13,0x12013,0x88⟩,
⟨29,12,0x3910083,0x8806d80⟩,
⟨29,17,0x3910083,0x19002628⟩,
⟨37,6,0x604011683,0x290094088⟩,
⟨37,31,0x604011683,0x10e5060a7⟩,
⟨41,9,0x12082850413,0x9204940f81⟩,
⟨41,32,0x12082850413,0x7c0a48125⟩,
⟨53,23,0x2d4101101a403,0x92904a480000⟩,
⟨53,30,0x2d4101101a403,0xad52300100189⟩]
theorem proof257 : Complete row257 := complete (gs:=gs257) (by decide +kernel)

def row258 : Row := ⟨3,3,1,1⟩
def gs258 : List Gate := [
⟨13,5,0x20b,0x84⟩,
⟨13,8,0x20b,0x103f⟩,
⟨17,4,0x12013,0x1800⟩,
⟨17,13,0x12013,0x60⟩,
⟨29,12,0x3910083,0x5044146⟩,
⟨29,17,0x3910083,0x560350⟩,
⟨37,6,0x604011683,0x1803050600⟩,
⟨37,31,0x604011683,0x2a0d60a89⟩,
⟨41,9,0x12082850413,0x4180182727⟩,
⟨41,32,0x12082850413,0x19390600609⟩,
⟨53,23,0x2d4101101a403,0x9009041048048⟩]
theorem proof258 : Complete row258 := complete (gs:=gs258) (by decide +kernel)

def row259 : Row := ⟨3,3,2,0⟩
def gs259 : List Gate := [
⟨13,5,0x20b,0x820⟩,
⟨13,8,0x20b,0x673⟩,
⟨17,4,0x12013,0x88⟩,
⟨17,13,0x12013,0x4400⟩,
⟨29,12,0x3910083,0x6309024⟩,
⟨29,17,0x3910083,0x1448a0a0⟩,
⟨37,6,0x604011683,0x400008d16⟩,
⟨37,31,0x604011683,0x1c3890247⟩,
⟨41,9,0x12082850413,0x13240201267⟩,
⟨41,32,0x12082850413,0x19920100933⟩,
⟨53,23,0x2d4101101a403,0x428420108508⟩]
theorem proof259 : Complete row259 := complete (gs:=gs259) (by decide +kernel)

#print axioms proof259
end QuartPair
