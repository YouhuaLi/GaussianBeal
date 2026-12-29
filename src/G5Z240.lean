import G5Full
namespace Grid335
open Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem work240 : column 240=true := by decide +kernel
theorem work241 : column 241=true := by decide +kernel
theorem work242 : column 242=true := by decide +kernel
theorem work243 : column 243=true := by decide +kernel
theorem work244 : column 244=true := by decide +kernel
theorem work245 : column 245=true := by decide +kernel
theorem work246 : column 246=true := by decide +kernel
theorem work247 : column 247=true := by decide +kernel
theorem work248 : column 248=true := by decide +kernel
theorem work249 : column 249=true := by decide +kernel
theorem work250 : column 250=true := by decide +kernel
theorem work251 : column 251=true := by decide +kernel
theorem work252 : column 252=true := by decide +kernel
theorem work253 : column 253=true := by decide +kernel
theorem work254 : column 254=true := by decide +kernel
theorem work255 : column 255=true := by decide +kernel
theorem work256 : column 256=true := by decide +kernel
theorem work257 : column 257=true := by decide +kernel
theorem work258 : column 258=true := by decide +kernel
theorem work259 : column 259=true := by decide +kernel
theorem work260 : column 260=true := by decide +kernel
theorem work261 : column 261=true := by decide +kernel
theorem work262 : column 262=true := by decide +kernel
theorem work263 : column 263=true := by decide +kernel
theorem batch240 : spanB column 240 24=true := by
  simp only [spanB,Nat.reduceAdd,work240,work241,work242,work243,work244,work245,work246,work247,work248,work249,work250,work251,work252,work253,work254,work255,work256,work257,work258,work259,work260,work261,work262,work263,Bool.and_true]
end Grid335
