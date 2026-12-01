import GoldbachBand03Common
import GoldbachBand03Shard8_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_32 : Covered 26374562818 26378757122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_33 : Covered 26378757122 26382951426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_34 : Covered 26382951426 26387145730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_35 : Covered 26387145730 26391340034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_36 : Covered 26391340034 26395534338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_37 : Covered 26395534338 26399728642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_38 : Covered 26399728642 26403922946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_39 : Covered 26403922946 26408117250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
