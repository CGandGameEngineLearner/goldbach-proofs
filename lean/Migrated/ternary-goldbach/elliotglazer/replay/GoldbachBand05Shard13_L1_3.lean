import GoldbachBand05Common
import GoldbachBand05Shard13_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_24 : Covered 53184553986 53188748290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_25 : Covered 53188748290 53192942594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_26 : Covered 53192942594 53197136898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_27 : Covered 53197136898 53201331202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_28 : Covered 53201331202 53205525506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_29 : Covered 53205525506 53209719810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_30 : Covered 53209719810 53213914114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_31 : Covered 53213914114 53218108418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
