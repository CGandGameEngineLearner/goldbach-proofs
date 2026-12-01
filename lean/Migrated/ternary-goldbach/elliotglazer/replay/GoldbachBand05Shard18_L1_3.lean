import GoldbachBand05Common
import GoldbachBand05Shard18_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_24 : Covered 55868908546 55873102850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_25 : Covered 55873102850 55877297154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_26 : Covered 55877297154 55881491458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_27 : Covered 55881491458 55885685762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_28 : Covered 55885685762 55889880066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_29 : Covered 55889880066 55894074370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_30 : Covered 55894074370 55898268674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_31 : Covered 55898268674 55902462978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
