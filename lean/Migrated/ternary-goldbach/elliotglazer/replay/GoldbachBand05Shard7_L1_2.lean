import GoldbachBand05Common
import GoldbachBand05Shard7_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_16 : Covered 49929774082 49933968386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_17 : Covered 49933968386 49938162690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_18 : Covered 49938162690 49942356994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_19 : Covered 49942356994 49946551298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_20 : Covered 49946551298 49950745602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_21 : Covered 49950745602 49954939906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_22 : Covered 49954939906 49959134210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_23 : Covered 49959134210 49963328514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
