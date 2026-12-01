import GoldbachBand02Common
import GoldbachBand02Shard10_L0_1
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_8 : Covered 20905190402 20909384706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_9 : Covered 20909384706 20913579010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_10 : Covered 20913579010 20917773314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_11 : Covered 20917773314 20921967618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_12 : Covered 20921967618 20926161922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_13 : Covered 20926161922 20930356226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_14 : Covered 20930356226 20934550530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_15 : Covered 20934550530 20938744834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
