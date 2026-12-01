import GoldbachBand04Common
import GoldbachBand04Shard12_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_40 : Covered 38219277314 38223471618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_41 : Covered 38223471618 38227665922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_42 : Covered 38227665922 38231860226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_43 : Covered 38231860226 38236054530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_44 : Covered 38236054530 38240248834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_45 : Covered 38240248834 38244443138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_46 : Covered 38244443138 38248637442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_47 : Covered 38248637442 38252831746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
