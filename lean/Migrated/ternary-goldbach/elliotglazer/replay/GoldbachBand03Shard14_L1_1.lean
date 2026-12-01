import GoldbachBand03Common
import GoldbachBand03Shard14_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_8 : Covered 29495124994 29499319298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_9 : Covered 29499319298 29503513602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_10 : Covered 29503513602 29507707906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_11 : Covered 29507707906 29511902210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_12 : Covered 29511902210 29516096514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_13 : Covered 29516096514 29520290818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_14 : Covered 29520290818 29524485122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_15 : Covered 29524485122 29528679426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
