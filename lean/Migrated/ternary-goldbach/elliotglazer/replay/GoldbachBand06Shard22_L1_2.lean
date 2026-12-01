import GoldbachBand06Common
import GoldbachBand06Shard22_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_16 : Covered 79457674242 79461868546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_17 : Covered 79461868546 79466062850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_18 : Covered 79466062850 79470257154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_19 : Covered 79470257154 79474451458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_20 : Covered 79474451458 79478645762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_21 : Covered 79478645762 79482840066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_22 : Covered 79482840066 79487034370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_23 : Covered 79487034370 79491228674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
