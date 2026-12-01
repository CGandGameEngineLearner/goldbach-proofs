import GoldbachBand06Common
import GoldbachBand06Shard7_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_8 : Covered 71371056130 71375250434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_9 : Covered 71375250434 71379444738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_10 : Covered 71379444738 71383639042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_11 : Covered 71383639042 71387833346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_12 : Covered 71387833346 71392027650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_13 : Covered 71392027650 71396221954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_14 : Covered 71396221954 71400416258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_15 : Covered 71400416258 71404610562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
