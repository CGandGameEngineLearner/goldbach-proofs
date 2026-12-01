import GoldbachBand04Common
import GoldbachBand04Shard8_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_80 : Covered 36239565826 36243760130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_81 : Covered 36243760130 36247954434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_82 : Covered 36247954434 36252148738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_83 : Covered 36252148738 36256343042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_84 : Covered 36256343042 36260537346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_85 : Covered 36260537346 36264731650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_86 : Covered 36264731650 36268925954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_87 : Covered 36268925954 36273120258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
