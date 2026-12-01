import GoldbachBand06Common
import GoldbachBand06Shard30_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_80 : Covered 84021076994 84025271298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_81 : Covered 84025271298 84029465602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_82 : Covered 84029465602 84033659906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_83 : Covered 84033659906 84037854210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_84 : Covered 84037854210 84042048514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_85 : Covered 84042048514 84046242818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_86 : Covered 84046242818 84050437122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_87 : Covered 84050437122 84054631426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
