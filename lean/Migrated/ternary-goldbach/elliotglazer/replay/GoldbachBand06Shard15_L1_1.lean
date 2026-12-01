import GoldbachBand06Common
import GoldbachBand06Shard15_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_8 : Covered 75666023426 75670217730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_9 : Covered 75670217730 75674412034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_10 : Covered 75674412034 75678606338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_11 : Covered 75678606338 75682800642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_12 : Covered 75682800642 75686994946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_13 : Covered 75686994946 75691189250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_14 : Covered 75691189250 75695383554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_15 : Covered 75695383554 75699577858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
