import GoldbachBand05Common
import GoldbachBand05Shard32_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_24 : Covered 63385101314 63389295618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_25 : Covered 63389295618 63393489922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_26 : Covered 63393489922 63397684226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_27 : Covered 63397684226 63401878530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_28 : Covered 63401878530 63406072834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_29 : Covered 63406072834 63410267138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_30 : Covered 63410267138 63414461442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_31 : Covered 63414461442 63418655746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
