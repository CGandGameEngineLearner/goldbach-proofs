import GoldbachBand05Common
import GoldbachBand05Shard22_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_16 : Covered 57982837762 57987032066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_17 : Covered 57987032066 57991226370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_18 : Covered 57991226370 57995420674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_19 : Covered 57995420674 57999614978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_20 : Covered 57999614978 58003809282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_21 : Covered 58003809282 58008003586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_22 : Covered 58008003586 58012197890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_23 : Covered 58012197890 58016392194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
