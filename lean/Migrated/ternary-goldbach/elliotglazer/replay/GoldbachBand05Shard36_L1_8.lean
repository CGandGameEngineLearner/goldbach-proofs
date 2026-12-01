import GoldbachBand05Common
import GoldbachBand05Shard36_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr36_64 : Covered 65700357122 65704551426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_65 : Covered 65704551426 65708745730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_66 : Covered 65708745730 65712940034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_67 : Covered 65712940034 65717134338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_68 : Covered 65717134338 65721328642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_69 : Covered 65721328642 65725522946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_70 : Covered 65725522946 65729717250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_71 : Covered 65729717250 65733911554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
