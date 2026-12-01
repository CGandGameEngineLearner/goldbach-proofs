import GoldbachBand03Common
import GoldbachBand03Shard9_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_32 : Covered 26911433730 26915628034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_33 : Covered 26915628034 26919822338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_34 : Covered 26919822338 26924016642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_35 : Covered 26924016642 26928210946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_36 : Covered 26928210946 26932405250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_37 : Covered 26932405250 26936599554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_38 : Covered 26936599554 26940793858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_39 : Covered 26940793858 26944988162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
