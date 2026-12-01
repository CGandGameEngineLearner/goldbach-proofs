import GoldbachBand06Common
import GoldbachBand06Shard15_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_40 : Covered 75800241154 75804435458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_41 : Covered 75804435458 75808629762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_42 : Covered 75808629762 75812824066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_43 : Covered 75812824066 75817018370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_44 : Covered 75817018370 75821212674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_45 : Covered 75821212674 75825406978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_46 : Covered 75825406978 75829601282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_47 : Covered 75829601282 75833795586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
