import GoldbachBand03Common
import GoldbachBand03Shard1_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_16 : Covered 22549357570 22553551874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_17 : Covered 22553551874 22557746178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_18 : Covered 22557746178 22561940482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_19 : Covered 22561940482 22566134786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_20 : Covered 22566134786 22570329090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_21 : Covered 22570329090 22574523394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_22 : Covered 22574523394 22578717698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_23 : Covered 22578717698 22582912002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
