import GoldbachBand06Common
import GoldbachBand06Shard18_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_0 : Covered 77243081730 77247276034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_1 : Covered 77247276034 77251470338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_2 : Covered 77251470338 77255664642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_3 : Covered 77255664642 77259858946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_4 : Covered 77259858946 77264053250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_5 : Covered 77264053250 77268247554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_6 : Covered 77268247554 77272441858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_7 : Covered 77272441858 77276636162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
