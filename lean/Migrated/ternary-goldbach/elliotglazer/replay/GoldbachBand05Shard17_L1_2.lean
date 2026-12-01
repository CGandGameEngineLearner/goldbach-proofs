import GoldbachBand05Common
import GoldbachBand05Shard17_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_16 : Covered 55298483202 55302677506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_17 : Covered 55302677506 55306871810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_18 : Covered 55306871810 55311066114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_19 : Covered 55311066114 55315260418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_20 : Covered 55315260418 55319454722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_21 : Covered 55319454722 55323649026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_22 : Covered 55323649026 55327843330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_23 : Covered 55327843330 55332037634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
