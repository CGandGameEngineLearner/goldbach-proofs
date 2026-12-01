import GoldbachBand06Common
import GoldbachBand06Shard5_L0_3
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_24 : Covered 70364423170 70368617474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_25 : Covered 70368617474 70372811778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_26 : Covered 70372811778 70377006082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_27 : Covered 70377006082 70381200386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_28 : Covered 70381200386 70385394690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_29 : Covered 70385394690 70389588994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_30 : Covered 70389588994 70393783298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_31 : Covered 70393783298 70397977602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
