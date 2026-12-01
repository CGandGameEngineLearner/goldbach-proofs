import GoldbachBand03Common
import GoldbachBand03Shard14_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_64 : Covered 29730006018 29734200322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_65 : Covered 29734200322 29738394626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_66 : Covered 29738394626 29742588930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_67 : Covered 29742588930 29746783234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_68 : Covered 29746783234 29750977538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_69 : Covered 29750977538 29755171842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_70 : Covered 29755171842 29759366146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_71 : Covered 29759366146 29763560450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
