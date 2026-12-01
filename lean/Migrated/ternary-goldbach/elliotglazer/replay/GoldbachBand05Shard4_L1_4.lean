import GoldbachBand05Common
import GoldbachBand05Shard4_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_32 : Covered 48386270210 48390464514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_33 : Covered 48390464514 48394658818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_34 : Covered 48394658818 48398853122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_35 : Covered 48398853122 48403047426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_36 : Covered 48403047426 48407241730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_37 : Covered 48407241730 48411436034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_38 : Covered 48411436034 48415630338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_39 : Covered 48415630338 48419824642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
