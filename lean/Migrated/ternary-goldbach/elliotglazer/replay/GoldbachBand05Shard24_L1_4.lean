import GoldbachBand05Common
import GoldbachBand05Shard24_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_32 : Covered 59123688450 59127882754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_33 : Covered 59127882754 59132077058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_34 : Covered 59132077058 59136271362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_35 : Covered 59136271362 59140465666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_36 : Covered 59140465666 59144659970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_37 : Covered 59144659970 59148854274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_38 : Covered 59148854274 59153048578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_39 : Covered 59153048578 59157242882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
