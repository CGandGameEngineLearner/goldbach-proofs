import GoldbachBand03Common
import GoldbachBand03Shard7_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_40 : Covered 25871246338 25875440642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_41 : Covered 25875440642 25879634946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_42 : Covered 25879634946 25883829250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_43 : Covered 25883829250 25888023554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_44 : Covered 25888023554 25892217858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_45 : Covered 25892217858 25896412162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_46 : Covered 25896412162 25900606466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_47 : Covered 25900606466 25904800770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
