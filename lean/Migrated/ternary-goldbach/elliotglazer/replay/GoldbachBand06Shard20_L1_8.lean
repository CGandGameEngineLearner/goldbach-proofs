import GoldbachBand06Common
import GoldbachBand06Shard20_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_64 : Covered 78585259010 78589453314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_65 : Covered 78589453314 78593647618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_66 : Covered 78593647618 78597841922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_67 : Covered 78597841922 78602036226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_68 : Covered 78602036226 78606230530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_69 : Covered 78606230530 78610424834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_70 : Covered 78610424834 78614619138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_71 : Covered 78614619138 78618813442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
