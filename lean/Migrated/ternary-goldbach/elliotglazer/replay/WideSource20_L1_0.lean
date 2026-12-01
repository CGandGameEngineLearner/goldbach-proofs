import Power10Common
import WideSource20_L0_0
import WideSource20_L0_1
namespace SmallGoldbach.WideSource20
open PrimeCoverage
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem h265344 : PrimeBitmap 3 b265344 := by
  have eqn : sourceBits ch265344=b265344 := by decide +kernel
  exact eqn ▸ source_sound ch265344 (by decide +kernel)
theorem h281728 : PrimeBitmap 3 b281728 := by
  have eqn : sourceBits ch281728=b281728 := by decide +kernel
  exact eqn ▸ source_sound ch281728 (by decide +kernel)
theorem h298112 : PrimeBitmap 3 b298112 := by
  have eqn : sourceBits ch298112=b298112 := by decide +kernel
  exact eqn ▸ source_sound ch298112 (by decide +kernel)
theorem h314496 : PrimeBitmap 3 b314496 := by
  have eqn : sourceBits ch314496=b314496 := by decide +kernel
  exact eqn ▸ source_sound ch314496 (by decide +kernel)
theorem h330880 : PrimeBitmap 3 b330880 := by
  have eqn : sourceBits ch330880=b330880 := by decide +kernel
  exact eqn ▸ source_sound ch330880 (by decide +kernel)
theorem h347264 : PrimeBitmap 3 b347264 := by
  have eqn : sourceBits ch347264=b347264 := by decide +kernel
  exact eqn ▸ source_sound ch347264 (by decide +kernel)
theorem h363648 : PrimeBitmap 3 b363648 := by
  have eqn : sourceBits ch363648=b363648 := by decide +kernel
  exact eqn ▸ source_sound ch363648 (by decide +kernel)
theorem h380032 : PrimeBitmap 3 b380032 := by
  have eqn : sourceBits ch380032=b380032 := by decide +kernel
  exact eqn ▸ source_sound ch380032 (by decide +kernel)
end SmallGoldbach.WideSource20
