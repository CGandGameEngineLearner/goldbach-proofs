import GoldbachBand05Common
import GoldbachBand05Shard31_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_0 : Covered 62747567106 62751761410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_1 : Covered 62751761410 62755955714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_2 : Covered 62755955714 62760150018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_3 : Covered 62760150018 62764344322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_4 : Covered 62764344322 62768538626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_5 : Covered 62768538626 62772732930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_6 : Covered 62772732930 62776927234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_7 : Covered 62776927234 62781121538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
