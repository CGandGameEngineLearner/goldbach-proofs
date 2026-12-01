import GoldbachBand01Common
import GoldbachBand01Shard1_L0_10
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_80 : Covered 12080374786 12084569090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_81 : Covered 12084569090 12088763394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_82 : Covered 12088763394 12092957698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_83 : Covered 12092957698 12097152002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_84 : Covered 12097152002 12101346306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_85 : Covered 12101346306 12105540610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_86 : Covered 12105540610 12109734914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_87 : Covered 12109734914 12113929218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
