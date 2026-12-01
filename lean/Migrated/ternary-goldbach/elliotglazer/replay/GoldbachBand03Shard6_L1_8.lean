import GoldbachBand03Common
import GoldbachBand03Shard6_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_64 : Covered 25435038722 25439233026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_65 : Covered 25439233026 25443427330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_66 : Covered 25443427330 25447621634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_67 : Covered 25447621634 25451815938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_68 : Covered 25451815938 25456010242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_69 : Covered 25456010242 25460204546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_70 : Covered 25460204546 25464398850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_71 : Covered 25464398850 25468593154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
