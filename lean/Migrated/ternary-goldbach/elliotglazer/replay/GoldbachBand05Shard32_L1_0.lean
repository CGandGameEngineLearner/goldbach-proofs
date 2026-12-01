import GoldbachBand05Common
import GoldbachBand05Shard32_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_0 : Covered 63284438018 63288632322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_1 : Covered 63288632322 63292826626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_2 : Covered 63292826626 63297020930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_3 : Covered 63297020930 63301215234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_4 : Covered 63301215234 63305409538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_5 : Covered 63305409538 63309603842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_6 : Covered 63309603842 63313798146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_7 : Covered 63313798146 63317992450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
