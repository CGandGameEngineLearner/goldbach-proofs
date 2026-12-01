import GoldbachBand03Common
import GoldbachBand03Shard11_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_16 : Covered 27918066690 27922260994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_17 : Covered 27922260994 27926455298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_18 : Covered 27926455298 27930649602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_19 : Covered 27930649602 27934843906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_20 : Covered 27934843906 27939038210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_21 : Covered 27939038210 27943232514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_22 : Covered 27943232514 27947426818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_23 : Covered 27947426818 27951621122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
