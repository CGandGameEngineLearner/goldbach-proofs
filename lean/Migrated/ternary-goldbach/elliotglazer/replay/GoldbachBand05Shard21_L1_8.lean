import GoldbachBand05Common
import GoldbachBand05Shard21_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr21_64 : Covered 57647293442 57651487746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_65 : Covered 57651487746 57655682050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_66 : Covered 57655682050 57659876354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_67 : Covered 57659876354 57664070658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_68 : Covered 57664070658 57668264962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_69 : Covered 57668264962 57672459266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_70 : Covered 57672459266 57676653570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_71 : Covered 57676653570 57680847874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
