import GoldbachBand04Common
import GoldbachBand04Shard2_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_80 : Covered 33018340354 33022534658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_81 : Covered 33022534658 33026728962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_82 : Covered 33026728962 33030923266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_83 : Covered 33030923266 33035117570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_84 : Covered 33035117570 33039311874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_85 : Covered 33039311874 33043506178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_86 : Covered 33043506178 33047700482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_87 : Covered 33047700482 33051894786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
