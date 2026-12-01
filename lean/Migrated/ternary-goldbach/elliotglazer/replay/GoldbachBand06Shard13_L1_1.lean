import GoldbachBand06Common
import GoldbachBand06Shard13_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_8 : Covered 74592281602 74596475906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_9 : Covered 74596475906 74600670210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_10 : Covered 74600670210 74604864514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_11 : Covered 74604864514 74609058818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_12 : Covered 74609058818 74613253122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_13 : Covered 74613253122 74617447426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_14 : Covered 74617447426 74621641730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_15 : Covered 74621641730 74625836034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
