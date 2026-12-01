import GoldbachBand05Common
import GoldbachBand05Shard32_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_40 : Covered 63452210178 63456404482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_41 : Covered 63456404482 63460598786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_42 : Covered 63460598786 63464793090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_43 : Covered 63464793090 63468987394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_44 : Covered 63468987394 63473181698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_45 : Covered 63473181698 63477376002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_46 : Covered 63477376002 63481570306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_47 : Covered 63481570306 63485764610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
