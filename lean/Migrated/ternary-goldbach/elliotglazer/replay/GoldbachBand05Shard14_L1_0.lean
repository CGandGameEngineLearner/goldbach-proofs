import GoldbachBand05Common
import GoldbachBand05Shard14_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_0 : Covered 53620761602 53624955906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_1 : Covered 53624955906 53629150210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_2 : Covered 53629150210 53633344514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_3 : Covered 53633344514 53637538818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_4 : Covered 53637538818 53641733122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_5 : Covered 53641733122 53645927426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_6 : Covered 53645927426 53650121730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_7 : Covered 53650121730 53654316034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
