import GoldbachBand05Common
import GoldbachBand05Shard3_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_64 : Covered 47983617026 47987811330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_65 : Covered 47987811330 47992005634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_66 : Covered 47992005634 47996199938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_67 : Covered 47996199938 48000394242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_68 : Covered 48000394242 48004588546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_69 : Covered 48004588546 48008782850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_70 : Covered 48008782850 48012977154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_71 : Covered 48012977154 48017171458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
