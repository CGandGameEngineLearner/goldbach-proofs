import GoldbachBand05Common
import GoldbachBand05Shard31_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_40 : Covered 62915339266 62919533570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_41 : Covered 62919533570 62923727874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_42 : Covered 62923727874 62927922178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_43 : Covered 62927922178 62932116482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_44 : Covered 62932116482 62936310786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_45 : Covered 62936310786 62940505090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_46 : Covered 62940505090 62944699394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_47 : Covered 62944699394 62948893698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
