import GoldbachBand06Common
import GoldbachBand06Shard24_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_80 : Covered 80799851522 80804045826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_81 : Covered 80804045826 80808240130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_82 : Covered 80808240130 80812434434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_83 : Covered 80812434434 80816628738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_84 : Covered 80816628738 80820823042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_85 : Covered 80820823042 80825017346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_86 : Covered 80825017346 80829211650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_87 : Covered 80829211650 80833405954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
