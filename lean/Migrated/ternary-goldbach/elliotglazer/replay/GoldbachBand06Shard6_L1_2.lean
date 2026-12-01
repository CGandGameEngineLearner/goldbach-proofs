import GoldbachBand06Common
import GoldbachBand06Shard6_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_16 : Covered 70867739650 70871933954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_17 : Covered 70871933954 70876128258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_18 : Covered 70876128258 70880322562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_19 : Covered 70880322562 70884516866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_20 : Covered 70884516866 70888711170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_21 : Covered 70888711170 70892905474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_22 : Covered 70892905474 70897099778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_23 : Covered 70897099778 70901294082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
