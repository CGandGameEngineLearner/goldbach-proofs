import GoldbachBand05Common
import GoldbachBand05Shard13_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_8 : Covered 53117445122 53121639426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_9 : Covered 53121639426 53125833730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_10 : Covered 53125833730 53130028034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_11 : Covered 53130028034 53134222338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_12 : Covered 53134222338 53138416642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_13 : Covered 53138416642 53142610946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_14 : Covered 53142610946 53146805250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_15 : Covered 53146805250 53150999554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
