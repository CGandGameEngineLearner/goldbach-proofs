import GoldbachBand06Common
import GoldbachBand06Shard48_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr48_8 : Covered 93382763522 93386957826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_9 : Covered 93386957826 93391152130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_10 : Covered 93391152130 93395346434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_11 : Covered 93395346434 93399540738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_12 : Covered 93399540738 93403735042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_13 : Covered 93403735042 93407929346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_14 : Covered 93407929346 93412123650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_15 : Covered 93412123650 93416317954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
