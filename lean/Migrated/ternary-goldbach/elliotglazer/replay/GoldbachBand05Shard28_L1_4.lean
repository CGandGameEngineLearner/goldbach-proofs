import GoldbachBand05Common
import GoldbachBand05Shard28_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr28_32 : Covered 61271172098 61275366402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_33 : Covered 61275366402 61279560706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_34 : Covered 61279560706 61283755010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_35 : Covered 61283755010 61287949314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_36 : Covered 61287949314 61292143618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_37 : Covered 61292143618 61296337922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_38 : Covered 61296337922 61300532226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_39 : Covered 61300532226 61304726530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
