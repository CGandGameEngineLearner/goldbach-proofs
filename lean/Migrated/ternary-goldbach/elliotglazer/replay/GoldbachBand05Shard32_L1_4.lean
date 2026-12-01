import GoldbachBand05Common
import GoldbachBand05Shard32_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_32 : Covered 63418655746 63422850050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_33 : Covered 63422850050 63427044354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_34 : Covered 63427044354 63431238658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_35 : Covered 63431238658 63435432962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_36 : Covered 63435432962 63439627266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_37 : Covered 63439627266 63443821570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_38 : Covered 63443821570 63448015874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_39 : Covered 63448015874 63452210178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
