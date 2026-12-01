import GoldbachBand05Common
import GoldbachBand05Shard19_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr19_0 : Covered 56305116162 56309310466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_1 : Covered 56309310466 56313504770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_2 : Covered 56313504770 56317699074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_3 : Covered 56317699074 56321893378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_4 : Covered 56321893378 56326087682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_5 : Covered 56326087682 56330281986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_6 : Covered 56330281986 56334476290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_7 : Covered 56334476290 56338670594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
