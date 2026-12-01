import GoldbachBand04Common
import GoldbachBand04Shard26_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr26_16 : Covered 45634806786 45639001090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_17 : Covered 45639001090 45643195394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_18 : Covered 45643195394 45647389698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_19 : Covered 45647389698 45651584002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_20 : Covered 45651584002 45655778306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_21 : Covered 45655778306 45659972610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_22 : Covered 45659972610 45664166914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_23 : Covered 45664166914 45668361218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
