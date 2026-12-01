import GoldbachBand06Common
import GoldbachBand06Shard50_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr50_16 : Covered 94490059778 94494254082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_17 : Covered 94494254082 94498448386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_18 : Covered 94498448386 94502642690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_19 : Covered 94502642690 94506836994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_20 : Covered 94506836994 94511031298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_21 : Covered 94511031298 94515225602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_22 : Covered 94515225602 94519419906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_23 : Covered 94519419906 94523614210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
