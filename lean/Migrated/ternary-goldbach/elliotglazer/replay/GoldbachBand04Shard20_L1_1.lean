import GoldbachBand04Common
import GoldbachBand04Shard20_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_8 : Covered 42380026882 42384221186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_9 : Covered 42384221186 42388415490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_10 : Covered 42388415490 42392609794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_11 : Covered 42392609794 42396804098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_12 : Covered 42396804098 42400998402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_13 : Covered 42400998402 42405192706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_14 : Covered 42405192706 42409387010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_15 : Covered 42409387010 42413581314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
