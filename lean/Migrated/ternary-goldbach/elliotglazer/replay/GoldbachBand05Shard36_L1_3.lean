import GoldbachBand05Common
import GoldbachBand05Shard36_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr36_24 : Covered 65532584962 65536779266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_25 : Covered 65536779266 65540973570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_26 : Covered 65540973570 65545167874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_27 : Covered 65545167874 65549362178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_28 : Covered 65549362178 65553556482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_29 : Covered 65553556482 65557750786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_30 : Covered 65557750786 65561945090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_31 : Covered 65561945090 65566139394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
