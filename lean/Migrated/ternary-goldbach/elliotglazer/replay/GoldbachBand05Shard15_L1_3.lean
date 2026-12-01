import GoldbachBand05Common
import GoldbachBand05Shard15_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_24 : Covered 54258295810 54262490114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_25 : Covered 54262490114 54266684418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_26 : Covered 54266684418 54270878722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_27 : Covered 54270878722 54275073026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_28 : Covered 54275073026 54279267330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_29 : Covered 54279267330 54283461634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_30 : Covered 54283461634 54287655938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_31 : Covered 54287655938 54291850242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
