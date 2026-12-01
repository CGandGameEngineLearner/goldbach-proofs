import GoldbachBand05Common
import GoldbachBand05Shard8_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_64 : Covered 50667971586 50672165890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_65 : Covered 50672165890 50676360194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_66 : Covered 50676360194 50680554498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_67 : Covered 50680554498 50684748802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_68 : Covered 50684748802 50688943106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_69 : Covered 50688943106 50693137410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_70 : Covered 50693137410 50697331714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_71 : Covered 50697331714 50701526018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
