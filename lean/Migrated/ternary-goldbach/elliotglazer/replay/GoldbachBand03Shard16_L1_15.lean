import GoldbachBand03Common
import GoldbachBand03Shard16_L0_15
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_120 : Covered 31038628866 31042823170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_121 : Covered 31042823170 31047017474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_122 : Covered 31047017474 31051211778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_123 : Covered 31051211778 31055406082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_124 : Covered 31055406082 31059600386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_125 : Covered 31059600386 31063794690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_126 : Covered 31063794690 31067988994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_127 : Covered 31067988994 31072183298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
