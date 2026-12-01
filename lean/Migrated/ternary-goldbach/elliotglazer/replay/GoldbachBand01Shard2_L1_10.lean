import GoldbachBand01Common
import GoldbachBand01Shard2_L0_10
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_80 : Covered 12617245698 12621440002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_81 : Covered 12621440002 12625634306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_82 : Covered 12625634306 12629828610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_83 : Covered 12629828610 12634022914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_84 : Covered 12634022914 12638217218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_85 : Covered 12638217218 12642411522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_86 : Covered 12642411522 12646605826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_87 : Covered 12646605826 12650800130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
