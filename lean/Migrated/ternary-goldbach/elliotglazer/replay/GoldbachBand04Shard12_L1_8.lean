import GoldbachBand04Common
import GoldbachBand04Shard12_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_64 : Covered 38319940610 38324134914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_65 : Covered 38324134914 38328329218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_66 : Covered 38328329218 38332523522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_67 : Covered 38332523522 38336717826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_68 : Covered 38336717826 38340912130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_69 : Covered 38340912130 38345106434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_70 : Covered 38345106434 38349300738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_71 : Covered 38349300738 38353495042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
