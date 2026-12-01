import GoldbachBand05Common
import GoldbachBand05Shard12_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_80 : Covered 52882564098 52886758402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_81 : Covered 52886758402 52890952706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_82 : Covered 52890952706 52895147010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_83 : Covered 52895147010 52899341314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_84 : Covered 52899341314 52903535618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_85 : Covered 52903535618 52907729922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_86 : Covered 52907729922 52911924226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_87 : Covered 52911924226 52916118530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
