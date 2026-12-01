import GoldbachBand04Common
import GoldbachBand04Shard22_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_16 : Covered 43487323138 43491517442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_17 : Covered 43491517442 43495711746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_18 : Covered 43495711746 43499906050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_19 : Covered 43499906050 43504100354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_20 : Covered 43504100354 43508294658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_21 : Covered 43508294658 43512488962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_22 : Covered 43512488962 43516683266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_23 : Covered 43516683266 43520877570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
