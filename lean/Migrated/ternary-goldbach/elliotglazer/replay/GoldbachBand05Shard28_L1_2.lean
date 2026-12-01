import GoldbachBand05Common
import GoldbachBand05Shard28_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr28_16 : Covered 61204063234 61208257538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_17 : Covered 61208257538 61212451842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_18 : Covered 61212451842 61216646146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_19 : Covered 61216646146 61220840450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_20 : Covered 61220840450 61225034754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_21 : Covered 61225034754 61229229058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_22 : Covered 61229229058 61233423362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_23 : Covered 61233423362 61237617666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
