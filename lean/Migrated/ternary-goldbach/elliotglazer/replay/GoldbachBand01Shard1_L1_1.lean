import GoldbachBand01Common
import GoldbachBand01Shard1_L0_1
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_8 : Covered 11778384898 11782579202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_9 : Covered 11782579202 11786773506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_10 : Covered 11786773506 11790967810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_11 : Covered 11790967810 11795162114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_12 : Covered 11795162114 11799356418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_13 : Covered 11799356418 11803550722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_14 : Covered 11803550722 11807745026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_15 : Covered 11807745026 11811939330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
