import GoldbachBand05Common
import GoldbachBand05Shard22_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_0 : Covered 57915728898 57919923202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_1 : Covered 57919923202 57924117506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_2 : Covered 57924117506 57928311810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_3 : Covered 57928311810 57932506114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_4 : Covered 57932506114 57936700418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_5 : Covered 57936700418 57940894722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_6 : Covered 57940894722 57945089026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_7 : Covered 57945089026 57949283330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
