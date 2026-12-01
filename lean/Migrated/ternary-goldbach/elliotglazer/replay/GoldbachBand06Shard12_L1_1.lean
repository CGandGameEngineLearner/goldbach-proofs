import GoldbachBand06Common
import GoldbachBand06Shard12_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_8 : Covered 74055410690 74059604994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_9 : Covered 74059604994 74063799298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_10 : Covered 74063799298 74067993602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_11 : Covered 74067993602 74072187906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_12 : Covered 74072187906 74076382210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_13 : Covered 74076382210 74080576514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_14 : Covered 74080576514 74084770818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_15 : Covered 74084770818 74088965122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
