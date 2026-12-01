import GoldbachBand03Common
import GoldbachBand03Shard13_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_8 : Covered 28958254082 28962448386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_9 : Covered 28962448386 28966642690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_10 : Covered 28966642690 28970836994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_11 : Covered 28970836994 28975031298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_12 : Covered 28975031298 28979225602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_13 : Covered 28979225602 28983419906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_14 : Covered 28983419906 28987614210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_15 : Covered 28987614210 28991808514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
