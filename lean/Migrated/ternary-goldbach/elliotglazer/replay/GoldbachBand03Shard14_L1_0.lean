import GoldbachBand03Common
import GoldbachBand03Shard14_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_0 : Covered 29461570562 29465764866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_1 : Covered 29465764866 29469959170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_2 : Covered 29469959170 29474153474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_3 : Covered 29474153474 29478347778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_4 : Covered 29478347778 29482542082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_5 : Covered 29482542082 29486736386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_6 : Covered 29486736386 29490930690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_7 : Covered 29490930690 29495124994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
