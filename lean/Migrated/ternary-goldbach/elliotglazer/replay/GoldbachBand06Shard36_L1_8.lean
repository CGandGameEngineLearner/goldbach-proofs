import GoldbachBand06Common
import GoldbachBand06Shard36_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr36_64 : Covered 87175193602 87179387906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_65 : Covered 87179387906 87183582210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_66 : Covered 87183582210 87187776514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_67 : Covered 87187776514 87191970818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_68 : Covered 87191970818 87196165122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_69 : Covered 87196165122 87200359426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_70 : Covered 87200359426 87204553730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_71 : Covered 87204553730 87208748034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
