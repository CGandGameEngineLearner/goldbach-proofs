import GoldbachBand05Common
import GoldbachBand05Shard28_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr28_40 : Covered 61304726530 61308920834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_41 : Covered 61308920834 61313115138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_42 : Covered 61313115138 61317309442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_43 : Covered 61317309442 61321503746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_44 : Covered 61321503746 61325698050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_45 : Covered 61325698050 61329892354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_46 : Covered 61329892354 61334086658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_47 : Covered 61334086658 61338280962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
