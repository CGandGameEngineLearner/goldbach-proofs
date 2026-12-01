import GoldbachBand04Common
import GoldbachBand04Shard15_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_16 : Covered 39729226754 39733421058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_17 : Covered 39733421058 39737615362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_18 : Covered 39737615362 39741809666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_19 : Covered 39741809666 39746003970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_20 : Covered 39746003970 39750198274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_21 : Covered 39750198274 39754392578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_22 : Covered 39754392578 39758586882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_23 : Covered 39758586882 39762781186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
