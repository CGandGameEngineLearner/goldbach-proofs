import Power10Common
import WideSource20_L0_6
import WideSource20_L0_7
namespace SmallGoldbach.WideSource20
open PrimeCoverage
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h658560 : PrimeBitmap 3 b658560 := by
  have eqn : sourceBits ch658560=b658560 := by decide +kernel
  exact eqn ▸ source_sound ch658560 (by decide +kernel)
theorem h674944 : PrimeBitmap 3 b674944 := by
  have eqn : sourceBits ch674944=b674944 := by decide +kernel
  exact eqn ▸ source_sound ch674944 (by decide +kernel)
theorem h691328 : PrimeBitmap 3 b691328 := by
  have eqn : sourceBits ch691328=b691328 := by decide +kernel
  exact eqn ▸ source_sound ch691328 (by decide +kernel)
theorem h707712 : PrimeBitmap 3 b707712 := by
  have eqn : sourceBits ch707712=b707712 := by decide +kernel
  exact eqn ▸ source_sound ch707712 (by decide +kernel)
theorem h724096 : PrimeBitmap 3 b724096 := by
  have eqn : sourceBits ch724096=b724096 := by decide +kernel
  exact eqn ▸ source_sound ch724096 (by decide +kernel)
theorem h740480 : PrimeBitmap 3 b740480 := by
  have eqn : sourceBits ch740480=b740480 := by decide +kernel
  exact eqn ▸ source_sound ch740480 (by decide +kernel)
theorem h756864 : PrimeBitmap 3 b756864 := by
  have eqn : sourceBits ch756864=b756864 := by decide +kernel
  exact eqn ▸ source_sound ch756864 (by decide +kernel)
theorem h773248 : PrimeBitmap 3 b773248 := by
  have eqn : sourceBits ch773248=b773248 := by decide +kernel
  exact eqn ▸ source_sound ch773248 (by decide +kernel)
end SmallGoldbach.WideSource20
