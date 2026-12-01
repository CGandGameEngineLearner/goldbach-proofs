import GoldbachBand06Common
import GoldbachBand06Shard12_L0_6
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_48 : Covered 74223182850 74227377154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_49 : Covered 74227377154 74231571458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_49 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_50 : Covered 74231571458 74235765762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_50 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_51 : Covered 74235765762 74239960066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_51 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_52 : Covered 74239960066 74244154370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_52 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_53 : Covered 74244154370 74248348674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_53 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_54 : Covered 74248348674 74252542978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_54 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_55 : Covered 74252542978 74256737282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_55 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
