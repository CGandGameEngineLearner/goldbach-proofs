import GoldbachBand05Common
import GoldbachBand05Shard16_L0_15
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_120 : Covered 55197819906 55202014210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_121 : Covered 55202014210 55206208514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_122 : Covered 55206208514 55210402818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_123 : Covered 55210402818 55214597122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_124 : Covered 55214597122 55218791426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_125 : Covered 55218791426 55222985730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_126 : Covered 55222985730 55227180034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_127 : Covered 55227180034 55231374338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
