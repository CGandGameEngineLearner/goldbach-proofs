import GoldbachBand06Common
import GoldbachBand06Shard43_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr43_80 : Covered 91000398850 91004593154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_81 : Covered 91004593154 91008787458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_82 : Covered 91008787458 91012981762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_83 : Covered 91012981762 91017176066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_84 : Covered 91017176066 91021370370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_85 : Covered 91021370370 91025564674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_86 : Covered 91025564674 91029758978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_87 : Covered 91029758978 91033953282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
