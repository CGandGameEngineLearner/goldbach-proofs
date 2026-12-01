import GoldbachBand03Common
import GoldbachBand03Shard5_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_64 : Covered 24898167810 24902362114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_65 : Covered 24902362114 24906556418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_66 : Covered 24906556418 24910750722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_67 : Covered 24910750722 24914945026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_68 : Covered 24914945026 24919139330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_69 : Covered 24919139330 24923333634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_70 : Covered 24923333634 24927527938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_71 : Covered 24927527938 24931722242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
