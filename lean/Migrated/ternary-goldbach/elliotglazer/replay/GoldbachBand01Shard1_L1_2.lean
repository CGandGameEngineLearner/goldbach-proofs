import GoldbachBand01Common
import GoldbachBand01Shard1_L0_2
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_16 : Covered 11811939330 11816133634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_17 : Covered 11816133634 11820327938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_18 : Covered 11820327938 11824522242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_19 : Covered 11824522242 11828716546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_20 : Covered 11828716546 11832910850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_21 : Covered 11832910850 11837105154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_22 : Covered 11837105154 11841299458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_23 : Covered 11841299458 11845493762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
