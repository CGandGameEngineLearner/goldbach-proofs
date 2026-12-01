import GoldbachBand02Common
import GoldbachBand02Shard3_L0_1
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_8 : Covered 17147094018 17151288322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_9 : Covered 17151288322 17155482626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_10 : Covered 17155482626 17159676930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_11 : Covered 17159676930 17163871234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_12 : Covered 17163871234 17168065538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_13 : Covered 17168065538 17172259842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_14 : Covered 17172259842 17176454146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_15 : Covered 17176454146 17180648450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
