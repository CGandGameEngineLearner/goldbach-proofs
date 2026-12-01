import GoldbachBand05Common
import GoldbachBand05Shard20_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_40 : Covered 57009759234 57013953538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_41 : Covered 57013953538 57018147842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_42 : Covered 57018147842 57022342146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_43 : Covered 57022342146 57026536450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_44 : Covered 57026536450 57030730754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_45 : Covered 57030730754 57034925058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_46 : Covered 57034925058 57039119362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_47 : Covered 57039119362 57043313666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
