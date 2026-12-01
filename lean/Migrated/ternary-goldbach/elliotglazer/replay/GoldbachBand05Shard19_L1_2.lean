import GoldbachBand05Common
import GoldbachBand05Shard19_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr19_16 : Covered 56372225026 56376419330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_17 : Covered 56376419330 56380613634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_18 : Covered 56380613634 56384807938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_19 : Covered 56384807938 56389002242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_20 : Covered 56389002242 56393196546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_21 : Covered 56393196546 56397390850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_22 : Covered 56397390850 56401585154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_23 : Covered 56401585154 56405779458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
