import GoldbachBand05Common
import GoldbachBand05Shard30_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_0 : Covered 62210696194 62214890498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_1 : Covered 62214890498 62219084802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_2 : Covered 62219084802 62223279106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_3 : Covered 62223279106 62227473410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_4 : Covered 62227473410 62231667714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_5 : Covered 62231667714 62235862018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_6 : Covered 62235862018 62240056322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_7 : Covered 62240056322 62244250626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
