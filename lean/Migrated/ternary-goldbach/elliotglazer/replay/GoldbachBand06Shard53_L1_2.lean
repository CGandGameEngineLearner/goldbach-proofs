import GoldbachBand06Common
import GoldbachBand06Shard53_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr53_16 : Covered 96100672514 96104866818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_17 : Covered 96104866818 96109061122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_18 : Covered 96109061122 96113255426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_19 : Covered 96113255426 96117449730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_20 : Covered 96117449730 96121644034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_21 : Covered 96121644034 96125838338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_22 : Covered 96125838338 96130032642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_23 : Covered 96130032642 96134226946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
