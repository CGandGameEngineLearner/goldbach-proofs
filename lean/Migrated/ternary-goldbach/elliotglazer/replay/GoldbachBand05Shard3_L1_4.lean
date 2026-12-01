import GoldbachBand05Common
import GoldbachBand05Shard3_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_32 : Covered 47849399298 47853593602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_33 : Covered 47853593602 47857787906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_34 : Covered 47857787906 47861982210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_35 : Covered 47861982210 47866176514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_36 : Covered 47866176514 47870370818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_37 : Covered 47870370818 47874565122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_38 : Covered 47874565122 47878759426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_39 : Covered 47878759426 47882953730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
