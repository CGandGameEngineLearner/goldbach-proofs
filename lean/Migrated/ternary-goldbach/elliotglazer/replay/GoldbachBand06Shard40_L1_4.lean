import GoldbachBand06Common
import GoldbachBand06Shard40_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr40_32 : Covered 89188459522 89192653826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_33 : Covered 89192653826 89196848130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_34 : Covered 89196848130 89201042434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_35 : Covered 89201042434 89205236738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_36 : Covered 89205236738 89209431042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_37 : Covered 89209431042 89213625346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_38 : Covered 89213625346 89217819650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_39 : Covered 89217819650 89222013954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
