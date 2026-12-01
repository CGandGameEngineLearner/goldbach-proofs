import GoldbachBand01Common
import GoldbachBand01Shard2_L0_0
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_0 : Covered 12281701378 12285895682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_1 : Covered 12285895682 12290089986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_2 : Covered 12290089986 12294284290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_3 : Covered 12294284290 12298478594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_4 : Covered 12298478594 12302672898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_5 : Covered 12302672898 12306867202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_6 : Covered 12306867202 12311061506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_7 : Covered 12311061506 12315255810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
