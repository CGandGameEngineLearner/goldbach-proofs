import GoldbachBand06Common
import GoldbachBand06Shard43_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr43_8 : Covered 90698408962 90702603266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_9 : Covered 90702603266 90706797570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_10 : Covered 90706797570 90710991874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_11 : Covered 90710991874 90715186178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_12 : Covered 90715186178 90719380482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_13 : Covered 90719380482 90723574786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_14 : Covered 90723574786 90727769090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr43_15 : Covered 90727769090 90731963394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r43_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
