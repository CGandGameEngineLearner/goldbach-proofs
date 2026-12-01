import GoldbachBand05Common
import GoldbachBand05Shard1_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_16 : Covered 46708548610 46712742914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_17 : Covered 46712742914 46716937218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_18 : Covered 46716937218 46721131522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_19 : Covered 46721131522 46725325826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_20 : Covered 46725325826 46729520130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_21 : Covered 46729520130 46733714434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_22 : Covered 46733714434 46737908738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_23 : Covered 46737908738 46742103042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
