import GoldbachBand06Common
import GoldbachBand06Shard15_L0_3
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_24 : Covered 75733132290 75737326594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_25 : Covered 75737326594 75741520898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_26 : Covered 75741520898 75745715202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_27 : Covered 75745715202 75749909506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_28 : Covered 75749909506 75754103810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_29 : Covered 75754103810 75758298114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_30 : Covered 75758298114 75762492418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_31 : Covered 75762492418 75766686722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
