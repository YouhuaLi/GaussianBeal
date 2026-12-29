import G5Full
namespace Grid335
open Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem work168 : column 168=true := by decide +kernel
theorem work169 : column 169=true := by decide +kernel
theorem work170 : column 170=true := by decide +kernel
theorem work171 : column 171=true := by decide +kernel
theorem work172 : column 172=true := by decide +kernel
theorem work173 : column 173=true := by decide +kernel
theorem work174 : column 174=true := by decide +kernel
theorem work175 : column 175=true := by decide +kernel
theorem work176 : column 176=true := by decide +kernel
theorem work177 : column 177=true := by decide +kernel
theorem work178 : column 178=true := by decide +kernel
theorem work179 : column 179=true := by decide +kernel
theorem work180 : column 180=true := by decide +kernel
theorem work181 : column 181=true := by decide +kernel
theorem work182 : column 182=true := by decide +kernel
theorem work183 : column 183=true := by decide +kernel
theorem work184 : column 184=true := by decide +kernel
theorem work185 : column 185=true := by decide +kernel
theorem work186 : column 186=true := by decide +kernel
theorem work187 : column 187=true := by decide +kernel
theorem work188 : column 188=true := by decide +kernel
theorem work189 : column 189=true := by decide +kernel
theorem work190 : column 190=true := by decide +kernel
theorem work191 : column 191=true := by decide +kernel
theorem batch168 : spanB column 168 24=true := by
  simp only [spanB,Nat.reduceAdd,work168,work169,work170,work171,work172,work173,work174,work175,work176,work177,work178,work179,work180,work181,work182,work183,work184,work185,work186,work187,work188,work189,work190,work191,Bool.and_true]
end Grid335
