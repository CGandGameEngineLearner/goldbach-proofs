import GoldbachBand04Common
import GoldbachBand04Shard10_L0_3
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_24 : Covered 37078426626 37082620930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_25 : Covered 37082620930 37086815234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_26 : Covered 37086815234 37091009538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_27 : Covered 37091009538 37095203842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_28 : Covered 37095203842 37099398146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_29 : Covered 37099398146 37103592450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_30 : Covered 37103592450 37107786754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_31 : Covered 37107786754 37111981058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
