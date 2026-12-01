import GoldbachBand05Common
import GoldbachBand05Shard2_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_32 : Covered 47312528386 47316722690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_33 : Covered 47316722690 47320916994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_34 : Covered 47320916994 47325111298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_35 : Covered 47325111298 47329305602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_36 : Covered 47329305602 47333499906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_37 : Covered 47333499906 47337694210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_38 : Covered 47337694210 47341888514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_39 : Covered 47341888514 47346082818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
