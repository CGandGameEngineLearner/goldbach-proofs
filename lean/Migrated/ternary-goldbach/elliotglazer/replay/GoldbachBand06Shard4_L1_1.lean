import GoldbachBand06Common
import GoldbachBand06Shard4_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_8 : Covered 69760443394 69764637698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_9 : Covered 69764637698 69768832002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_10 : Covered 69768832002 69773026306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_11 : Covered 69773026306 69777220610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_12 : Covered 69777220610 69781414914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_13 : Covered 69781414914 69785609218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_14 : Covered 69785609218 69789803522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_15 : Covered 69789803522 69793997826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
