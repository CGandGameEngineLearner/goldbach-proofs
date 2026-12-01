import GoldbachBand04Common
import GoldbachBand04Shard21_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr21_8 : Covered 42916897794 42921092098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_9 : Covered 42921092098 42925286402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_10 : Covered 42925286402 42929480706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_11 : Covered 42929480706 42933675010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_12 : Covered 42933675010 42937869314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_13 : Covered 42937869314 42942063618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_14 : Covered 42942063618 42946257922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_15 : Covered 42946257922 42950452226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
