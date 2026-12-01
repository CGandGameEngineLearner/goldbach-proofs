import GoldbachBand02Common
import GoldbachBand02Shard9_L0_5
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_40 : Covered 20502537218 20506731522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_41 : Covered 20506731522 20510925826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_42 : Covered 20510925826 20515120130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_43 : Covered 20515120130 20519314434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_44 : Covered 20519314434 20523508738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_45 : Covered 20523508738 20527703042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_46 : Covered 20527703042 20531897346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_47 : Covered 20531897346 20536091650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
