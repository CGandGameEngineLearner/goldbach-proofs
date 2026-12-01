import GoldbachBand06Common
import GoldbachBand06Shard15_L0_15
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_120 : Covered 76135785474 76139979778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_121 : Covered 76139979778 76144174082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_122 : Covered 76144174082 76148368386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_123 : Covered 76148368386 76152562690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_124 : Covered 76152562690 76156756994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_125 : Covered 76156756994 76160951298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_126 : Covered 76160951298 76165145602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_127 : Covered 76165145602 76169339906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
