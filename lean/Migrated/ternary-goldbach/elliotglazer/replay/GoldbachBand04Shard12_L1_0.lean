import GoldbachBand04Common
import GoldbachBand04Shard12_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_0 : Covered 38051505154 38055699458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_1 : Covered 38055699458 38059893762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_2 : Covered 38059893762 38064088066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_3 : Covered 38064088066 38068282370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_4 : Covered 38068282370 38072476674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_5 : Covered 38072476674 38076670978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_6 : Covered 38076670978 38080865282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_7 : Covered 38080865282 38085059586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
