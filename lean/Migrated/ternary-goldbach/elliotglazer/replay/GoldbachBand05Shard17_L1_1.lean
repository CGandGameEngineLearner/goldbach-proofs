import GoldbachBand05Common
import GoldbachBand05Shard17_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_8 : Covered 55264928770 55269123074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_9 : Covered 55269123074 55273317378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_10 : Covered 55273317378 55277511682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_11 : Covered 55277511682 55281705986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_12 : Covered 55281705986 55285900290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_13 : Covered 55285900290 55290094594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_14 : Covered 55290094594 55294288898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_15 : Covered 55294288898 55298483202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
