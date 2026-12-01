import GoldbachBand01Common
import GoldbachBand01Shard5_L0_10
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_80 : Covered 14227858434 14232052738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_81 : Covered 14232052738 14236247042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_82 : Covered 14236247042 14240441346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_83 : Covered 14240441346 14244635650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_84 : Covered 14244635650 14248829954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_85 : Covered 14248829954 14253024258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_86 : Covered 14253024258 14257218562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_87 : Covered 14257218562 14261412866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
