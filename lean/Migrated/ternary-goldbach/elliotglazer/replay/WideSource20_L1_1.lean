import Power10Common
import WideSource20_L0_2
import WideSource20_L0_3
namespace SmallGoldbach.WideSource20
open PrimeCoverage
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h396416 : PrimeBitmap 3 b396416 := by
  have eqn : sourceBits ch396416=b396416 := by decide +kernel
  exact eqn ▸ source_sound ch396416 (by decide +kernel)
theorem h412800 : PrimeBitmap 3 b412800 := by
  have eqn : sourceBits ch412800=b412800 := by decide +kernel
  exact eqn ▸ source_sound ch412800 (by decide +kernel)
theorem h429184 : PrimeBitmap 3 b429184 := by
  have eqn : sourceBits ch429184=b429184 := by decide +kernel
  exact eqn ▸ source_sound ch429184 (by decide +kernel)
theorem h445568 : PrimeBitmap 3 b445568 := by
  have eqn : sourceBits ch445568=b445568 := by decide +kernel
  exact eqn ▸ source_sound ch445568 (by decide +kernel)
theorem h461952 : PrimeBitmap 3 b461952 := by
  have eqn : sourceBits ch461952=b461952 := by decide +kernel
  exact eqn ▸ source_sound ch461952 (by decide +kernel)
theorem h478336 : PrimeBitmap 3 b478336 := by
  have eqn : sourceBits ch478336=b478336 := by decide +kernel
  exact eqn ▸ source_sound ch478336 (by decide +kernel)
theorem h494720 : PrimeBitmap 3 b494720 := by
  have eqn : sourceBits ch494720=b494720 := by decide +kernel
  exact eqn ▸ source_sound ch494720 (by decide +kernel)
theorem h511104 : PrimeBitmap 3 b511104 := by
  have eqn : sourceBits ch511104=b511104 := by decide +kernel
  exact eqn ▸ source_sound ch511104 (by decide +kernel)
end SmallGoldbach.WideSource20
