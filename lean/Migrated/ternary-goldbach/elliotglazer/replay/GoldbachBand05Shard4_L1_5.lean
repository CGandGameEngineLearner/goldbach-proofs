import GoldbachBand05Common
import GoldbachBand05Shard4_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_40 : Covered 48419824642 48424018946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_41 : Covered 48424018946 48428213250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_42 : Covered 48428213250 48432407554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_43 : Covered 48432407554 48436601858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_44 : Covered 48436601858 48440796162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_45 : Covered 48440796162 48444990466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_46 : Covered 48444990466 48449184770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_47 : Covered 48449184770 48453379074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
