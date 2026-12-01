import GoldbachBand05Common
import GoldbachBand05Shard9_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_64 : Covered 51204842498 51209036802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_65 : Covered 51209036802 51213231106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_66 : Covered 51213231106 51217425410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_67 : Covered 51217425410 51221619714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_68 : Covered 51221619714 51225814018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_69 : Covered 51225814018 51230008322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_70 : Covered 51230008322 51234202626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_71 : Covered 51234202626 51238396930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
