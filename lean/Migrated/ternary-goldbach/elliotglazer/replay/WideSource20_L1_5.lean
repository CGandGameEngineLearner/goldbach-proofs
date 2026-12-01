import Power10Common
import WideSource20_L0_10
import WideSource20_L0_11
namespace SmallGoldbach.WideSource20
open PrimeCoverage
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h920704 : PrimeBitmap 3 b920704 := by
  have eqn : sourceBits ch920704=b920704 := by decide +kernel
  exact eqn ▸ source_sound ch920704 (by decide +kernel)
theorem h937088 : PrimeBitmap 3 b937088 := by
  have eqn : sourceBits ch937088=b937088 := by decide +kernel
  exact eqn ▸ source_sound ch937088 (by decide +kernel)
theorem h953472 : PrimeBitmap 3 b953472 := by
  have eqn : sourceBits ch953472=b953472 := by decide +kernel
  exact eqn ▸ source_sound ch953472 (by decide +kernel)
theorem h969856 : PrimeBitmap 3 b969856 := by
  have eqn : sourceBits ch969856=b969856 := by decide +kernel
  exact eqn ▸ source_sound ch969856 (by decide +kernel)
theorem h986240 : PrimeBitmap 3 b986240 := by
  have eqn : sourceBits ch986240=b986240 := by decide +kernel
  exact eqn ▸ source_sound ch986240 (by decide +kernel)
theorem h1002624 : PrimeBitmap 3 b1002624 := by
  have eqn : sourceBits ch1002624=b1002624 := by decide +kernel
  exact eqn ▸ source_sound ch1002624 (by decide +kernel)
theorem h1019008 : PrimeBitmap 3 b1019008 := by
  have eqn : sourceBits ch1019008=b1019008 := by decide +kernel
  exact eqn ▸ source_sound ch1019008 (by decide +kernel)
theorem h1035392 : PrimeBitmap 3 b1035392 := by
  have eqn : sourceBits ch1035392=b1035392 := by decide +kernel
  exact eqn ▸ source_sound ch1035392 (by decide +kernel)
end SmallGoldbach.WideSource20
