import GoldbachBand03Common
import GoldbachBand03Shard17_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_32 : Covered 31206401026 31210595330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_33 : Covered 31210595330 31214789634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_34 : Covered 31214789634 31218983938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_35 : Covered 31218983938 31223178242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_36 : Covered 31223178242 31227372546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_37 : Covered 31227372546 31231566850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_38 : Covered 31231566850 31235761154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_39 : Covered 31235761154 31239955458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
