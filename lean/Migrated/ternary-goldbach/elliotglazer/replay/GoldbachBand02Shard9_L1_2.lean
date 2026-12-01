import GoldbachBand02Common
import GoldbachBand02Shard9_L0_2
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_16 : Covered 20401873922 20406068226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_17 : Covered 20406068226 20410262530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_18 : Covered 20410262530 20414456834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_19 : Covered 20414456834 20418651138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_20 : Covered 20418651138 20422845442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_21 : Covered 20422845442 20427039746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_22 : Covered 20427039746 20431234050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_23 : Covered 20431234050 20435428354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
