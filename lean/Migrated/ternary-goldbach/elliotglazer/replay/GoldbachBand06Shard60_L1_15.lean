import GoldbachBand06Common
import GoldbachBand06Shard60_L0_15
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr60_120 : Covered 100294976514 100299170818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_121 : Covered 100299170818 100303365122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_122 : Covered 100303365122 100307559426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_123 : Covered 100307559426 100311753730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_124 : Covered 100311753730 100315948034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_125 : Covered 100315948034 100320142338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_126 : Covered 100320142338 100324336642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_127 : Covered 100324336642 100328530946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
