import FastHex
import PrefixFactorial
import Power10Common_L0_2
import Power10Common_L1_0
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem certifiedSource : PrimeBitmap 3 bits := by
  have h : sourceBits segments = bits := by decide +kernel
  exact h ▸ source_sound segments (by decide +kernel)
end SmallGoldbach.Power10
