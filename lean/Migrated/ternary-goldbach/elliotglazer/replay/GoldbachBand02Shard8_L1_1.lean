import GoldbachBand02Common
import GoldbachBand02Shard8_L0_1
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_8 : Covered 19831448578 19835642882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_9 : Covered 19835642882 19839837186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_10 : Covered 19839837186 19844031490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_11 : Covered 19844031490 19848225794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_12 : Covered 19848225794 19852420098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_13 : Covered 19852420098 19856614402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_14 : Covered 19856614402 19860808706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_15 : Covered 19860808706 19865003010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
