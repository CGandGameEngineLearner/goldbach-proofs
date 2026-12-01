import GoldbachBand04Common
import GoldbachBand04Shard21_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr21_32 : Covered 43017561090 43021755394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_33 : Covered 43021755394 43025949698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_34 : Covered 43025949698 43030144002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_35 : Covered 43030144002 43034338306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_36 : Covered 43034338306 43038532610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_37 : Covered 43038532610 43042726914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_38 : Covered 43042726914 43046921218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_39 : Covered 43046921218 43051115522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
