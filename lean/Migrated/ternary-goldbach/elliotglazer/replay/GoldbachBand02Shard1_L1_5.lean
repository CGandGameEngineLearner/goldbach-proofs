import GoldbachBand02Common
import GoldbachBand02Shard1_L0_5
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_40 : Covered 16207569922 16211764226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_41 : Covered 16211764226 16215958530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_42 : Covered 16215958530 16220152834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_43 : Covered 16220152834 16224347138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_44 : Covered 16224347138 16228541442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_45 : Covered 16228541442 16232735746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_46 : Covered 16232735746 16236930050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_47 : Covered 16236930050 16241124354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
