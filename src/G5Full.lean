import G5Grid
import G5T61E11
import G5T61E50
import G5T241E64
import G5T241E177
import G5T181E19
import G5T181E162
import G5T281E53
import G5T281E228
namespace Grid335
open Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
def checkPair := testPair t61E11 t61E50 t241E64 t241E177 t181E19 t181E162 t281E53 t281E228
def column (a : Nat) := spanB (checkPair a) 0 264
end Grid335
