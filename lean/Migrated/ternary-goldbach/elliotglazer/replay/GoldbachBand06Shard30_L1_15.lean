import GoldbachBand06Common
import GoldbachBand06Shard30_L0_15
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_120 : Covered 84188849154 84193043458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_121 : Covered 84193043458 84197237762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_122 : Covered 84197237762 84201432066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_123 : Covered 84201432066 84205626370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_124 : Covered 84205626370 84209820674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_125 : Covered 84209820674 84214014978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_126 : Covered 84214014978 84218209282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_127 : Covered 84218209282 84222403586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
