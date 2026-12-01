import GoldbachBand02Common
import GoldbachBand02Shard3_L0_3
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_24 : Covered 17214202882 17218397186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_25 : Covered 17218397186 17222591490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_26 : Covered 17222591490 17226785794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_27 : Covered 17226785794 17230980098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_28 : Covered 17230980098 17235174402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_29 : Covered 17235174402 17239368706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_30 : Covered 17239368706 17243563010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_31 : Covered 17243563010 17247757314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
