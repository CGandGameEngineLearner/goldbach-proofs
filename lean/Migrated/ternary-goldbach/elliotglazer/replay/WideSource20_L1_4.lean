import Power10Common
import WideSource20_L0_8
import WideSource20_L0_9
namespace SmallGoldbach.WideSource20
open PrimeCoverage
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h789632 : PrimeBitmap 3 b789632 := by
  have eqn : sourceBits ch789632=b789632 := by decide +kernel
  exact eqn ▸ source_sound ch789632 (by decide +kernel)
theorem h806016 : PrimeBitmap 3 b806016 := by
  have eqn : sourceBits ch806016=b806016 := by decide +kernel
  exact eqn ▸ source_sound ch806016 (by decide +kernel)
theorem h822400 : PrimeBitmap 3 b822400 := by
  have eqn : sourceBits ch822400=b822400 := by decide +kernel
  exact eqn ▸ source_sound ch822400 (by decide +kernel)
theorem h838784 : PrimeBitmap 3 b838784 := by
  have eqn : sourceBits ch838784=b838784 := by decide +kernel
  exact eqn ▸ source_sound ch838784 (by decide +kernel)
theorem h855168 : PrimeBitmap 3 b855168 := by
  have eqn : sourceBits ch855168=b855168 := by decide +kernel
  exact eqn ▸ source_sound ch855168 (by decide +kernel)
theorem h871552 : PrimeBitmap 3 b871552 := by
  have eqn : sourceBits ch871552=b871552 := by decide +kernel
  exact eqn ▸ source_sound ch871552 (by decide +kernel)
theorem h887936 : PrimeBitmap 3 b887936 := by
  have eqn : sourceBits ch887936=b887936 := by decide +kernel
  exact eqn ▸ source_sound ch887936 (by decide +kernel)
theorem h904320 : PrimeBitmap 3 b904320 := by
  have eqn : sourceBits ch904320=b904320 := by decide +kernel
  exact eqn ▸ source_sound ch904320 (by decide +kernel)
end SmallGoldbach.WideSource20
