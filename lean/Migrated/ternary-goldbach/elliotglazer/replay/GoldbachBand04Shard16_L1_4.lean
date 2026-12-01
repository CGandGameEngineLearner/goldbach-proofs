import GoldbachBand04Common
import GoldbachBand04Shard16_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_32 : Covered 40333206530 40337400834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_33 : Covered 40337400834 40341595138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_34 : Covered 40341595138 40345789442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_35 : Covered 40345789442 40349983746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_36 : Covered 40349983746 40354178050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_37 : Covered 40354178050 40358372354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_38 : Covered 40358372354 40362566658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_39 : Covered 40362566658 40366760962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
