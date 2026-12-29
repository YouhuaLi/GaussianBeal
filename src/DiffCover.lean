import DiffTable
namespace QuartDiff
set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
def gates19 : List Gate := []
theorem cert19 : good 19 gates19 = true := by decide +kernel
#print axioms cert19
def gates17 : List Gate := []
theorem cert17 : good 17 gates17 = true := by decide +kernel
#print axioms cert17
def gates13 : List Gate := [(53, 563499709251601), (79, 37857330525270427443217)]
theorem cert13 : good 13 gates13 = true := by decide +kernel
#print axioms cert13
def gates11 : List Gate := [(23, 524305), (67, 9232942186063216657)]
theorem cert11 : good 11 gates11 = true := by decide +kernel
#print axioms cert11
def gates7 : List Gate := [(29, 34079761), (43, 550041583633), (71, 442796171561465315353), (113, 649037185297375682997825912700945)]
theorem cert7 : good 7 gates7 = true := by decide +kernel
#print axioms cert7
def gates5 : List Gate := [(11, 145), (31, 152045713), (41, 206762446897), (61, 256723045832589937), (71, 189224931076933173841), (101, 158456533119727474176514064401)]
theorem cert5 : good 5 gates5 = true := by decide +kernel
#print axioms cert5
end QuartDiff
