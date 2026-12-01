import GoldbachBand05Common
import GoldbachBand05Shard13_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_40 : Covered 53251662850 53255857154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_41 : Covered 53255857154 53260051458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_42 : Covered 53260051458 53264245762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_43 : Covered 53264245762 53268440066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_44 : Covered 53268440066 53272634370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_45 : Covered 53272634370 53276828674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_46 : Covered 53276828674 53281022978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_47 : Covered 53281022978 53285217282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
