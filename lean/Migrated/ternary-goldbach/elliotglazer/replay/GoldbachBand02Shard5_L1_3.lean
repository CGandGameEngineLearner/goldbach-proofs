import GoldbachBand02Common
import GoldbachBand02Shard5_L0_3
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_24 : Covered 18287944706 18292139010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_25 : Covered 18292139010 18296333314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_26 : Covered 18296333314 18300527618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_27 : Covered 18300527618 18304721922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_28 : Covered 18304721922 18308916226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_29 : Covered 18308916226 18313110530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_30 : Covered 18313110530 18317304834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_31 : Covered 18317304834 18321499138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
