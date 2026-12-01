import GoldbachBand03Common
import GoldbachBand03Shard14_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_32 : Covered 29595788290 29599982594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_33 : Covered 29599982594 29604176898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_34 : Covered 29604176898 29608371202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_35 : Covered 29608371202 29612565506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_36 : Covered 29612565506 29616759810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_37 : Covered 29616759810 29620954114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_38 : Covered 29620954114 29625148418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_39 : Covered 29625148418 29629342722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
