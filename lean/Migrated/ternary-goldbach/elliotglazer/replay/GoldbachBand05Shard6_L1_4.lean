import GoldbachBand05Common
import GoldbachBand05Shard6_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_32 : Covered 49460012034 49464206338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_33 : Covered 49464206338 49468400642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_34 : Covered 49468400642 49472594946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_35 : Covered 49472594946 49476789250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_36 : Covered 49476789250 49480983554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_37 : Covered 49480983554 49485177858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_38 : Covered 49485177858 49489372162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_39 : Covered 49489372162 49493566466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
