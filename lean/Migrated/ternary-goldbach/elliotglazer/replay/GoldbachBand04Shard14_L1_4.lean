import GoldbachBand04Common
import GoldbachBand04Shard14_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_32 : Covered 39259464706 39263659010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_33 : Covered 39263659010 39267853314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_34 : Covered 39267853314 39272047618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_35 : Covered 39272047618 39276241922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_36 : Covered 39276241922 39280436226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_37 : Covered 39280436226 39284630530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_38 : Covered 39284630530 39288824834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_39 : Covered 39288824834 39293019138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
