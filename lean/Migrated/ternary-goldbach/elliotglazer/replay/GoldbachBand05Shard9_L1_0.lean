import GoldbachBand05Common
import GoldbachBand05Shard9_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_0 : Covered 50936407042 50940601346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_1 : Covered 50940601346 50944795650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_2 : Covered 50944795650 50948989954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_3 : Covered 50948989954 50953184258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_4 : Covered 50953184258 50957378562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_5 : Covered 50957378562 50961572866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_6 : Covered 50961572866 50965767170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_7 : Covered 50965767170 50969961474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
