import GoldbachBand06Common
import GoldbachBand06Shard30_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_64 : Covered 83953968130 83958162434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_65 : Covered 83958162434 83962356738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_66 : Covered 83962356738 83966551042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_67 : Covered 83966551042 83970745346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_68 : Covered 83970745346 83974939650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_69 : Covered 83974939650 83979133954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_70 : Covered 83979133954 83983328258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_71 : Covered 83983328258 83987522562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
