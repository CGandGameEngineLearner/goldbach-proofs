import GoldbachBand06Common
import GoldbachBand06Shard12_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_32 : Covered 74156073986 74160268290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_33 : Covered 74160268290 74164462594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_34 : Covered 74164462594 74168656898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_35 : Covered 74168656898 74172851202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_36 : Covered 74172851202 74177045506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_37 : Covered 74177045506 74181239810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_38 : Covered 74181239810 74185434114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_39 : Covered 74185434114 74189628418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
