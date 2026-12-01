import GoldbachBand01Common
import GoldbachBand01Shard2_L0_5
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_40 : Covered 12449473538 12453667842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_41 : Covered 12453667842 12457862146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_42 : Covered 12457862146 12462056450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_43 : Covered 12462056450 12466250754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_44 : Covered 12466250754 12470445058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_45 : Covered 12470445058 12474639362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_46 : Covered 12474639362 12478833666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_47 : Covered 12478833666 12483027970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
