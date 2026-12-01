import GoldbachBand05Common
import GoldbachBand05Shard34_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr34_64 : Covered 64626615298 64630809602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r34_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr34_65 : Covered 64630809602 64635003906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r34_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr34_66 : Covered 64635003906 64639198210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r34_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr34_67 : Covered 64639198210 64643392514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r34_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr34_68 : Covered 64643392514 64647586818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r34_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr34_69 : Covered 64647586818 64651781122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r34_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr34_70 : Covered 64651781122 64655975426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r34_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr34_71 : Covered 64655975426 64660169730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r34_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
