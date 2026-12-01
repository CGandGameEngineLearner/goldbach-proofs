import GoldbachBand04Common
import GoldbachBand04Shard15_L0_15
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_120 : Covered 40165434370 40169628674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_121 : Covered 40169628674 40173822978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_122 : Covered 40173822978 40178017282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_123 : Covered 40178017282 40182211586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_124 : Covered 40182211586 40186405890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_125 : Covered 40186405890 40190600194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_126 : Covered 40190600194 40194794498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_127 : Covered 40194794498 40198988802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
