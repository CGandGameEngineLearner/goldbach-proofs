import GoldbachBand03Common
import GoldbachBand03Shard15_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_40 : Covered 30166213634 30170407938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_41 : Covered 30170407938 30174602242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_42 : Covered 30174602242 30178796546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_43 : Covered 30178796546 30182990850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_44 : Covered 30182990850 30187185154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_45 : Covered 30187185154 30191379458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_46 : Covered 30191379458 30195573762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_47 : Covered 30195573762 30199768066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
