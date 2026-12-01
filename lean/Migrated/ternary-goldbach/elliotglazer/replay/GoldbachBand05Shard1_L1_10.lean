import GoldbachBand05Common
import GoldbachBand05Shard1_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_80 : Covered 46976984066 46981178370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_81 : Covered 46981178370 46985372674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_82 : Covered 46985372674 46989566978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_83 : Covered 46989566978 46993761282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_84 : Covered 46993761282 46997955586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_85 : Covered 46997955586 47002149890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_86 : Covered 47002149890 47006344194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_87 : Covered 47006344194 47010538498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
