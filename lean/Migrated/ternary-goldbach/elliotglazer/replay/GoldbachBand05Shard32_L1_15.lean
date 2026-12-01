import GoldbachBand05Common
import GoldbachBand05Shard32_L0_15
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_120 : Covered 63787754498 63791948802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_121 : Covered 63791948802 63796143106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_122 : Covered 63796143106 63800337410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_123 : Covered 63800337410 63804531714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_124 : Covered 63804531714 63808726018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_125 : Covered 63808726018 63812920322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_126 : Covered 63812920322 63817114626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_127 : Covered 63817114626 63821308930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
