import GoldbachBand05Common
import GoldbachBand05Shard14_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_32 : Covered 53754979330 53759173634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_33 : Covered 53759173634 53763367938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_34 : Covered 53763367938 53767562242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_35 : Covered 53767562242 53771756546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_36 : Covered 53771756546 53775950850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_37 : Covered 53775950850 53780145154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_38 : Covered 53780145154 53784339458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_39 : Covered 53784339458 53788533762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
