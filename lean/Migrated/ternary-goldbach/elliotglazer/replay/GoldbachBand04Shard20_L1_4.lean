import GoldbachBand04Common
import GoldbachBand04Shard20_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_32 : Covered 42480690178 42484884482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_33 : Covered 42484884482 42489078786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_34 : Covered 42489078786 42493273090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_35 : Covered 42493273090 42497467394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_36 : Covered 42497467394 42501661698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_37 : Covered 42501661698 42505856002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_38 : Covered 42505856002 42510050306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_39 : Covered 42510050306 42514244610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
