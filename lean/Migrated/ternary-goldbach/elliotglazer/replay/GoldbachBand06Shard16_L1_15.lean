import GoldbachBand06Common
import GoldbachBand06Shard16_L0_15
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_120 : Covered 76672656386 76676850690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_121 : Covered 76676850690 76681044994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_122 : Covered 76681044994 76685239298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_123 : Covered 76685239298 76689433602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_124 : Covered 76689433602 76693627906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_125 : Covered 76693627906 76697822210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_126 : Covered 76697822210 76702016514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_127 : Covered 76702016514 76706210818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
