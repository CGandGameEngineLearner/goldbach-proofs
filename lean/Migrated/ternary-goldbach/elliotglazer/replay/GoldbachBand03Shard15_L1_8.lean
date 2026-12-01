import GoldbachBand03Common
import GoldbachBand03Shard15_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_64 : Covered 30266876930 30271071234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_65 : Covered 30271071234 30275265538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_66 : Covered 30275265538 30279459842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_67 : Covered 30279459842 30283654146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_68 : Covered 30283654146 30287848450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_69 : Covered 30287848450 30292042754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_70 : Covered 30292042754 30296237058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_71 : Covered 30296237058 30300431362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
