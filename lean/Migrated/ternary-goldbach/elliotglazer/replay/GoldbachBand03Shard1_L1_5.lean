import GoldbachBand03Common
import GoldbachBand03Shard1_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_40 : Covered 22650020866 22654215170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_41 : Covered 22654215170 22658409474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_42 : Covered 22658409474 22662603778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_43 : Covered 22662603778 22666798082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_44 : Covered 22666798082 22670992386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_45 : Covered 22670992386 22675186690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_46 : Covered 22675186690 22679380994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_47 : Covered 22679380994 22683575298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
