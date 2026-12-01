import GoldbachBand03Common
import GoldbachBand03Shard13_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_24 : Covered 29025362946 29029557250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_25 : Covered 29029557250 29033751554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_26 : Covered 29033751554 29037945858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_27 : Covered 29037945858 29042140162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_28 : Covered 29042140162 29046334466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_29 : Covered 29046334466 29050528770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_30 : Covered 29050528770 29054723074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_31 : Covered 29054723074 29058917378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
