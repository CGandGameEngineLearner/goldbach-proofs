import GoldbachBand02Common
import GoldbachBand02Shard6_L0_2
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_16 : Covered 18791261186 18795455490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_17 : Covered 18795455490 18799649794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_18 : Covered 18799649794 18803844098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_19 : Covered 18803844098 18808038402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_20 : Covered 18808038402 18812232706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_21 : Covered 18812232706 18816427010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_22 : Covered 18816427010 18820621314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_23 : Covered 18820621314 18824815618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
