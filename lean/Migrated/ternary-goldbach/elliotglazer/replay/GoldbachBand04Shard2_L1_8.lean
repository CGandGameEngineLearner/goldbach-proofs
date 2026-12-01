import GoldbachBand04Common
import GoldbachBand04Shard2_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_64 : Covered 32951231490 32955425794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_65 : Covered 32955425794 32959620098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_66 : Covered 32959620098 32963814402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_67 : Covered 32963814402 32968008706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_68 : Covered 32968008706 32972203010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_69 : Covered 32972203010 32976397314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_70 : Covered 32976397314 32980591618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_71 : Covered 32980591618 32984785922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
