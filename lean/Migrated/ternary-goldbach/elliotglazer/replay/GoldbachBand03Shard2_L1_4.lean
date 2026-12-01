import GoldbachBand03Common
import GoldbachBand03Shard2_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_32 : Covered 23153337346 23157531650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_33 : Covered 23157531650 23161725954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_34 : Covered 23161725954 23165920258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_35 : Covered 23165920258 23170114562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_36 : Covered 23170114562 23174308866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_37 : Covered 23174308866 23178503170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_38 : Covered 23178503170 23182697474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_39 : Covered 23182697474 23186891778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
