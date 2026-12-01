import GoldbachBand05Common
import GoldbachBand05Shard38_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr38_8 : Covered 66539217922 66543412226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_9 : Covered 66543412226 66547606530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_10 : Covered 66547606530 66551800834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_11 : Covered 66551800834 66555995138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_12 : Covered 66555995138 66560189442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_13 : Covered 66560189442 66564383746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_14 : Covered 66564383746 66568578050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_15 : Covered 66568578050 66572772354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
