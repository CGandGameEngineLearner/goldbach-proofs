import GoldbachBand05Common
import GoldbachBand05Shard16_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_80 : Covered 55030047746 55034242050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_81 : Covered 55034242050 55038436354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_82 : Covered 55038436354 55042630658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_83 : Covered 55042630658 55046824962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_84 : Covered 55046824962 55051019266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_85 : Covered 55051019266 55055213570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_86 : Covered 55055213570 55059407874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_87 : Covered 55059407874 55063602178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
