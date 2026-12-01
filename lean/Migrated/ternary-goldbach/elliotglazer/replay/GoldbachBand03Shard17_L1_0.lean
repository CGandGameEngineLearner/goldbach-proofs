import GoldbachBand03Common
import GoldbachBand03Shard17_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_0 : Covered 31072183298 31076377602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_1 : Covered 31076377602 31080571906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_2 : Covered 31080571906 31084766210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_3 : Covered 31084766210 31088960514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_4 : Covered 31088960514 31093154818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_5 : Covered 31093154818 31097349122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_6 : Covered 31097349122 31101543426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_7 : Covered 31101543426 31105737730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
