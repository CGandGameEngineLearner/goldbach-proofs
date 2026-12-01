import GoldbachBand06Common
import GoldbachBand06Shard9_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_16 : Covered 72478352386 72482546690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_17 : Covered 72482546690 72486740994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_18 : Covered 72486740994 72490935298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_19 : Covered 72490935298 72495129602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_20 : Covered 72495129602 72499323906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_21 : Covered 72499323906 72503518210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_22 : Covered 72503518210 72507712514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_23 : Covered 72507712514 72511906818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
