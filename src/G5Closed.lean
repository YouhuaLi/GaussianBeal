import G5End
import G5Clear
import G5Audit61
import G5Audit241
import G5Audit181
import G5Audit281

noncomputable section
namespace GB33.Golden
open Grid335 Sieve335
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
theorem prepared61E11 : ready t61E11 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,audit61,sparse61E11⟩
theorem prepared61E50 : ready t61E50 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,audit61,sparse61E50⟩
theorem prepared241E64 : ready t241E64 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,audit241,sparse241E64⟩
theorem prepared241E177 : ready t241E177 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,audit241,sparse241E177⟩
theorem prepared181E19 : ready t181E19 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,audit181,sparse181E19⟩
theorem prepared181E162 : ready t181E162 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,audit181,sparse181E162⟩
theorem prepared281E53 : ready t281E53 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,audit281,sparse281E53⟩
theorem prepared281E228 : ready t281E228 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,audit281,sparse281E228⟩

theorem no_targets {r s : G} (t : Targets r s) : False :=
  last_check prepared61E11 prepared61E50 prepared241E64 prepared241E177 prepared181E19 prepared181E162 prepared281E53 prepared281E228 finished t
#print axioms no_targets
end GB33.Golden
