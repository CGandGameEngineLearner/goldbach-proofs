import GoldbachBand05Common
import GoldbachBand05Shard25_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_32 : Covered 59660559362 59664753666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_33 : Covered 59664753666 59668947970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_34 : Covered 59668947970 59673142274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_35 : Covered 59673142274 59677336578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_36 : Covered 59677336578 59681530882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_37 : Covered 59681530882 59685725186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_38 : Covered 59685725186 59689919490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_39 : Covered 59689919490 59694113794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
