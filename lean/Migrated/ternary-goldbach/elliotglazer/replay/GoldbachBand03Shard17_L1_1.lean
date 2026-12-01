import GoldbachBand03Common
import GoldbachBand03Shard17_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_8 : Covered 31105737730 31109932034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_9 : Covered 31109932034 31114126338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_10 : Covered 31114126338 31118320642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_11 : Covered 31118320642 31122514946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_12 : Covered 31122514946 31126709250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_13 : Covered 31126709250 31130903554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_14 : Covered 31130903554 31135097858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_15 : Covered 31135097858 31139292162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
