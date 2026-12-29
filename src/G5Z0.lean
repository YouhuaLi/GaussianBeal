import G5Full
namespace Grid335
open Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
theorem work0 : column 0=true := by decide +kernel
theorem work1 : column 1=true := by decide +kernel
theorem work2 : column 2=true := by decide +kernel
theorem work3 : column 3=true := by decide +kernel
theorem work4 : column 4=true := by decide +kernel
theorem work5 : column 5=true := by decide +kernel
theorem work6 : column 6=true := by decide +kernel
theorem work7 : column 7=true := by decide +kernel
theorem work8 : column 8=true := by decide +kernel
theorem work9 : column 9=true := by decide +kernel
theorem work10 : column 10=true := by decide +kernel
theorem work11 : column 11=true := by decide +kernel
theorem work12 : column 12=true := by decide +kernel
theorem work13 : column 13=true := by decide +kernel
theorem work14 : column 14=true := by decide +kernel
theorem work15 : column 15=true := by decide +kernel
theorem work16 : column 16=true := by decide +kernel
theorem work17 : column 17=true := by decide +kernel
theorem work18 : column 18=true := by decide +kernel
theorem work19 : column 19=true := by decide +kernel
theorem work20 : column 20=true := by decide +kernel
theorem work21 : column 21=true := by decide +kernel
theorem work22 : column 22=true := by decide +kernel
theorem work23 : column 23=true := by decide +kernel
theorem batch0 : spanB column 0 24=true := by
  simp only [spanB,Nat.reduceAdd,work0,work1,work2,work3,work4,work5,work6,work7,work8,work9,work10,work11,work12,work13,work14,work15,work16,work17,work18,work19,work20,work21,work22,work23,Bool.and_true]
end Grid335
