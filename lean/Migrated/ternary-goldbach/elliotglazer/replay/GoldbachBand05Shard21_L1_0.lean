import GoldbachBand05Common
import GoldbachBand05Shard21_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr21_0 : Covered 57378857986 57383052290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_1 : Covered 57383052290 57387246594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_2 : Covered 57387246594 57391440898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_3 : Covered 57391440898 57395635202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_4 : Covered 57395635202 57399829506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_5 : Covered 57399829506 57404023810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_6 : Covered 57404023810 57408218114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_7 : Covered 57408218114 57412412418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
