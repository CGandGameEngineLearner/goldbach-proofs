import GoldbachBand02Common
import GoldbachBand02Shard6_L0_8
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_64 : Covered 18992587778 18996782082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_65 : Covered 18996782082 19000976386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_66 : Covered 19000976386 19005170690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_67 : Covered 19005170690 19009364994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_68 : Covered 19009364994 19013559298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_69 : Covered 19013559298 19017753602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_70 : Covered 19017753602 19021947906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_71 : Covered 19021947906 19026142210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
