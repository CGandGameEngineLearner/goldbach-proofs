import GoldbachBand04Common
import GoldbachBand04Shard3_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_64 : Covered 33488102402 33492296706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_65 : Covered 33492296706 33496491010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_66 : Covered 33496491010 33500685314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_67 : Covered 33500685314 33504879618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_68 : Covered 33504879618 33509073922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_69 : Covered 33509073922 33513268226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_70 : Covered 33513268226 33517462530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_71 : Covered 33517462530 33521656834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
