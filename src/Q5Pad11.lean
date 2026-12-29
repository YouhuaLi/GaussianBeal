import Q5Bit11L0
import Q5Bit11L3
import Q5Bit11L6
import Q5Bit11L9
import Q5Bit11L12
import Q5Bit11L15
import Q5Bit11L18
namespace Sieve335
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
def pad11 : Nat := sheet11X0 ||| ((sheet11X1 ||| ((sheet11X2 ||| ((sheet11X3 ||| ((sheet11X4 ||| ((sheet11X5 ||| ((sheet11X6 ||| ((sheet11X7 ||| ((sheet11X8 ||| ((sheet11X9 ||| ((sheet11X10 ||| ((sheet11X11 ||| ((sheet11X12 ||| ((sheet11X13 ||| ((sheet11X14 ||| ((sheet11X15 ||| ((sheet11X16 ||| ((sheet11X17 ||| ((sheet11X18 ||| ((0) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)) <<< 143640)
theorem align11D0 : align pad11 2729160 19 11=true := by decide +kernel
theorem align11D1 : align pad11 2729160 380 209=true := by decide +kernel
theorem align11D2 : align pad11 2729160 6840 4180=true := by decide +kernel
theorem align11D3 : align pad11 2729160 143640 75240=true := by decide +kernel
theorem align11D4 : align pad11 2729160 2729160 1580040=true := by decide +kernel
end Sieve335
