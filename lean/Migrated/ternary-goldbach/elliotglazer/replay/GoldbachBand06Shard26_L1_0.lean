import GoldbachBand06Common
import GoldbachBand06Shard26_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr26_0 : Covered 81538049026 81542243330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_1 : Covered 81542243330 81546437634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_2 : Covered 81546437634 81550631938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_3 : Covered 81550631938 81554826242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_4 : Covered 81554826242 81559020546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_5 : Covered 81559020546 81563214850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_6 : Covered 81563214850 81567409154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_7 : Covered 81567409154 81571603458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
