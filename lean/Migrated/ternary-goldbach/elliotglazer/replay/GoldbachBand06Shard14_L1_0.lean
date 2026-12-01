import GoldbachBand06Common
import GoldbachBand06Shard14_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_0 : Covered 75095598082 75099792386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_1 : Covered 75099792386 75103986690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_2 : Covered 75103986690 75108180994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_3 : Covered 75108180994 75112375298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_4 : Covered 75112375298 75116569602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_5 : Covered 75116569602 75120763906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_6 : Covered 75120763906 75124958210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_7 : Covered 75124958210 75129152514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
