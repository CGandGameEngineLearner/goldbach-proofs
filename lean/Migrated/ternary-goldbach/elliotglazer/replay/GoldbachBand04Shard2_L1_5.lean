import GoldbachBand04Common
import GoldbachBand04Shard2_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_40 : Covered 32850568194 32854762498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_41 : Covered 32854762498 32858956802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_42 : Covered 32858956802 32863151106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_43 : Covered 32863151106 32867345410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_44 : Covered 32867345410 32871539714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_45 : Covered 32871539714 32875734018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_46 : Covered 32875734018 32879928322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_47 : Covered 32879928322 32884122626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
