import GoldbachBand05Common
import GoldbachBand05Shard31_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_64 : Covered 63016002562 63020196866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_65 : Covered 63020196866 63024391170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_66 : Covered 63024391170 63028585474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_67 : Covered 63028585474 63032779778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_68 : Covered 63032779778 63036974082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_69 : Covered 63036974082 63041168386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_70 : Covered 63041168386 63045362690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_71 : Covered 63045362690 63049556994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
