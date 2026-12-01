import GoldbachBand05Common
import GoldbachBand05Shard30_L0_6
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_48 : Covered 62412022786 62416217090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_49 : Covered 62416217090 62420411394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_49 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_50 : Covered 62420411394 62424605698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_50 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_51 : Covered 62424605698 62428800002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_51 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_52 : Covered 62428800002 62432994306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_52 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_53 : Covered 62432994306 62437188610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_53 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_54 : Covered 62437188610 62441382914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_54 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_55 : Covered 62441382914 62445577218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_55 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
