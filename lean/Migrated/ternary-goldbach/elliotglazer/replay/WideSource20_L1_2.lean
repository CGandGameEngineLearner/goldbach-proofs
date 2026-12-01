import Power10Common
import WideSource20_L0_4
import WideSource20_L0_5
namespace SmallGoldbach.WideSource20
open PrimeCoverage
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h527488 : PrimeBitmap 3 b527488 := by
  have eqn : sourceBits ch527488=b527488 := by decide +kernel
  exact eqn ▸ source_sound ch527488 (by decide +kernel)
theorem h543872 : PrimeBitmap 3 b543872 := by
  have eqn : sourceBits ch543872=b543872 := by decide +kernel
  exact eqn ▸ source_sound ch543872 (by decide +kernel)
theorem h560256 : PrimeBitmap 3 b560256 := by
  have eqn : sourceBits ch560256=b560256 := by decide +kernel
  exact eqn ▸ source_sound ch560256 (by decide +kernel)
theorem h576640 : PrimeBitmap 3 b576640 := by
  have eqn : sourceBits ch576640=b576640 := by decide +kernel
  exact eqn ▸ source_sound ch576640 (by decide +kernel)
theorem h593024 : PrimeBitmap 3 b593024 := by
  have eqn : sourceBits ch593024=b593024 := by decide +kernel
  exact eqn ▸ source_sound ch593024 (by decide +kernel)
theorem h609408 : PrimeBitmap 3 b609408 := by
  have eqn : sourceBits ch609408=b609408 := by decide +kernel
  exact eqn ▸ source_sound ch609408 (by decide +kernel)
theorem h625792 : PrimeBitmap 3 b625792 := by
  have eqn : sourceBits ch625792=b625792 := by decide +kernel
  exact eqn ▸ source_sound ch625792 (by decide +kernel)
theorem h642176 : PrimeBitmap 3 b642176 := by
  have eqn : sourceBits ch642176=b642176 := by decide +kernel
  exact eqn ▸ source_sound ch642176 (by decide +kernel)
end SmallGoldbach.WideSource20
