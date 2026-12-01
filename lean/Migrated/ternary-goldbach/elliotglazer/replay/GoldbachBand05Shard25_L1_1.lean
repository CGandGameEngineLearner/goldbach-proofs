import GoldbachBand05Common
import GoldbachBand05Shard25_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_8 : Covered 59559896066 59564090370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_9 : Covered 59564090370 59568284674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_10 : Covered 59568284674 59572478978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_11 : Covered 59572478978 59576673282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_12 : Covered 59576673282 59580867586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_13 : Covered 59580867586 59585061890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_14 : Covered 59585061890 59589256194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_15 : Covered 59589256194 59593450498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
