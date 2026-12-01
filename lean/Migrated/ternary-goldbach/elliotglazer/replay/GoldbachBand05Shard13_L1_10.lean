import GoldbachBand05Common
import GoldbachBand05Shard13_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_80 : Covered 53419435010 53423629314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_81 : Covered 53423629314 53427823618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_82 : Covered 53427823618 53432017922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_83 : Covered 53432017922 53436212226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_84 : Covered 53436212226 53440406530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_85 : Covered 53440406530 53444600834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_86 : Covered 53444600834 53448795138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_87 : Covered 53448795138 53452989442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
