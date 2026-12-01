import GoldbachBand01Common
import GoldbachBand01Shard2_L0_4
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_32 : Covered 12415919106 12420113410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_33 : Covered 12420113410 12424307714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_34 : Covered 12424307714 12428502018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_35 : Covered 12428502018 12432696322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_36 : Covered 12432696322 12436890626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_37 : Covered 12436890626 12441084930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_38 : Covered 12441084930 12445279234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_39 : Covered 12445279234 12449473538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
