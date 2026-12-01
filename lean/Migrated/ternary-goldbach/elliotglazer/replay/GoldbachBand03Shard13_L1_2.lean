import GoldbachBand03Common
import GoldbachBand03Shard13_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_16 : Covered 28991808514 28996002818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_17 : Covered 28996002818 29000197122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_18 : Covered 29000197122 29004391426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_19 : Covered 29004391426 29008585730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_20 : Covered 29008585730 29012780034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_21 : Covered 29012780034 29016974338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_22 : Covered 29016974338 29021168642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_23 : Covered 29021168642 29025362946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
