import GoldbachBand01Common
import GoldbachBand01Shard3_L0_0
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_0 : Covered 12818572290 12822766594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_1 : Covered 12822766594 12826960898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_2 : Covered 12826960898 12831155202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_3 : Covered 12831155202 12835349506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_4 : Covered 12835349506 12839543810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_5 : Covered 12839543810 12843738114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_6 : Covered 12843738114 12847932418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_7 : Covered 12847932418 12852126722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
