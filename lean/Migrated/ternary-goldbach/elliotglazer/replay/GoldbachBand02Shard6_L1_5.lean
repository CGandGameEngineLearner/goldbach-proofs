import GoldbachBand02Common
import GoldbachBand02Shard6_L0_5
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_40 : Covered 18891924482 18896118786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_41 : Covered 18896118786 18900313090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_42 : Covered 18900313090 18904507394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_43 : Covered 18904507394 18908701698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_44 : Covered 18908701698 18912896002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_45 : Covered 18912896002 18917090306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_46 : Covered 18917090306 18921284610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_47 : Covered 18921284610 18925478914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
