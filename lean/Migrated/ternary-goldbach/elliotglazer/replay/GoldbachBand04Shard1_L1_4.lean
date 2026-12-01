import GoldbachBand04Common
import GoldbachBand04Shard1_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_32 : Covered 32280142850 32284337154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_33 : Covered 32284337154 32288531458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_34 : Covered 32288531458 32292725762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_35 : Covered 32292725762 32296920066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_36 : Covered 32296920066 32301114370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_37 : Covered 32301114370 32305308674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_38 : Covered 32305308674 32309502978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_39 : Covered 32309502978 32313697282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
