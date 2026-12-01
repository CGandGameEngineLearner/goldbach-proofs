import GoldbachBand06Common
import GoldbachBand06Shard30_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_16 : Covered 83752641538 83756835842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_17 : Covered 83756835842 83761030146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_18 : Covered 83761030146 83765224450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_19 : Covered 83765224450 83769418754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_20 : Covered 83769418754 83773613058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_21 : Covered 83773613058 83777807362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_22 : Covered 83777807362 83782001666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_23 : Covered 83782001666 83786195970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
