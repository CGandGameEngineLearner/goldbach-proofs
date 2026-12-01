import GoldbachBand02Common
import GoldbachBand02Shard9_L0_1
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_8 : Covered 20368319490 20372513794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_9 : Covered 20372513794 20376708098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_10 : Covered 20376708098 20380902402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_11 : Covered 20380902402 20385096706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_12 : Covered 20385096706 20389291010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_13 : Covered 20389291010 20393485314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_14 : Covered 20393485314 20397679618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_15 : Covered 20397679618 20401873922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
