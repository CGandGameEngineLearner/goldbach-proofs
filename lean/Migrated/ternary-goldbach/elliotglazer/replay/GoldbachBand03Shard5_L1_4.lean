import GoldbachBand03Common
import GoldbachBand03Shard5_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_32 : Covered 24763950082 24768144386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_33 : Covered 24768144386 24772338690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_34 : Covered 24772338690 24776532994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_35 : Covered 24776532994 24780727298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_36 : Covered 24780727298 24784921602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_37 : Covered 24784921602 24789115906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_38 : Covered 24789115906 24793310210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_39 : Covered 24793310210 24797504514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
