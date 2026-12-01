import GoldbachBand06Common
import GoldbachBand06Shard15_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_0 : Covered 75632468994 75636663298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_1 : Covered 75636663298 75640857602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_2 : Covered 75640857602 75645051906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_3 : Covered 75645051906 75649246210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_4 : Covered 75649246210 75653440514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_5 : Covered 75653440514 75657634818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_6 : Covered 75657634818 75661829122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_7 : Covered 75661829122 75666023426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
