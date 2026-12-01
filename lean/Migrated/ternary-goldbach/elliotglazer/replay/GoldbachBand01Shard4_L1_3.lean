import GoldbachBand01Common
import GoldbachBand01Shard4_L0_3
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_24 : Covered 13456106498 13460300802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_25 : Covered 13460300802 13464495106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_26 : Covered 13464495106 13468689410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_27 : Covered 13468689410 13472883714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_28 : Covered 13472883714 13477078018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_29 : Covered 13477078018 13481272322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_30 : Covered 13481272322 13485466626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_31 : Covered 13485466626 13489660930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
