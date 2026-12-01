import FastHex
import PrefixFactorial
import Power10Common_L0_0
import Power10Common_L0_1
import Power10Common_L0_2
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def segments : List Segment := segmentsPart0 ++ segmentsPart1 ++ segmentsPart2 ++ segmentsPart3 ++ segmentsPart4 ++ segmentsPart5 ++ segmentsPart6 ++ segmentsPart7 ++ segmentsPart8 ++ segmentsPart9 ++ segmentsPart10 ++ segmentsPart11 ++ segmentsPart12 ++ segmentsPart13 ++ segmentsPart14 ++ segmentsPart15 ++ segmentsPart16
theorem fac_eq : fac = Nat.factorial 100000 := factorial_of_product 12 (by decide +kernel)
end SmallGoldbach.Power10
