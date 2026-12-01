import GoldbachBand03Common
import GoldbachBand03Shard7_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_24 : Covered 25804137474 25808331778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_25 : Covered 25808331778 25812526082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_26 : Covered 25812526082 25816720386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_27 : Covered 25816720386 25820914690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_28 : Covered 25820914690 25825108994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_29 : Covered 25825108994 25829303298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_30 : Covered 25829303298 25833497602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_31 : Covered 25833497602 25837691906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
