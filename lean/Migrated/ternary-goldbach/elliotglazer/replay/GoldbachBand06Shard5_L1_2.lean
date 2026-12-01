import GoldbachBand06Common
import GoldbachBand06Shard5_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_16 : Covered 70330868738 70335063042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_17 : Covered 70335063042 70339257346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_18 : Covered 70339257346 70343451650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_19 : Covered 70343451650 70347645954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_20 : Covered 70347645954 70351840258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_21 : Covered 70351840258 70356034562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_22 : Covered 70356034562 70360228866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_23 : Covered 70360228866 70364423170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
