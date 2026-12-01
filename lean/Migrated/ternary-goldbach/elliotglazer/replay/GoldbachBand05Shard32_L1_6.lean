import GoldbachBand05Common
import GoldbachBand05Shard32_L0_6
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_48 : Covered 63485764610 63489958914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_49 : Covered 63489958914 63494153218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_49 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_50 : Covered 63494153218 63498347522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_50 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_51 : Covered 63498347522 63502541826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_51 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_52 : Covered 63502541826 63506736130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_52 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_53 : Covered 63506736130 63510930434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_53 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_54 : Covered 63510930434 63515124738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_54 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_55 : Covered 63515124738 63519319042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_55 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
