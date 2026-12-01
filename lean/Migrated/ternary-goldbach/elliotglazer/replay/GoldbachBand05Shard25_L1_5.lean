import GoldbachBand05Common
import GoldbachBand05Shard25_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_40 : Covered 59694113794 59698308098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_41 : Covered 59698308098 59702502402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_42 : Covered 59702502402 59706696706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_43 : Covered 59706696706 59710891010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_44 : Covered 59710891010 59715085314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_45 : Covered 59715085314 59719279618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_46 : Covered 59719279618 59723473922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_47 : Covered 59723473922 59727668226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
