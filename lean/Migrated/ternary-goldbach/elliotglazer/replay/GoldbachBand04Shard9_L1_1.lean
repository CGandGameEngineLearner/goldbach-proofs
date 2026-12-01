import GoldbachBand04Common
import GoldbachBand04Shard9_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_8 : Covered 36474446850 36478641154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_9 : Covered 36478641154 36482835458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_10 : Covered 36482835458 36487029762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_11 : Covered 36487029762 36491224066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_12 : Covered 36491224066 36495418370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_13 : Covered 36495418370 36499612674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_14 : Covered 36499612674 36503806978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_15 : Covered 36503806978 36508001282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
