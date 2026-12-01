import GoldbachBand06Common
import GoldbachBand06Shard32_L0_3
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_24 : Covered 84859937794 84864132098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_25 : Covered 84864132098 84868326402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_26 : Covered 84868326402 84872520706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_27 : Covered 84872520706 84876715010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_28 : Covered 84876715010 84880909314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_29 : Covered 84880909314 84885103618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_30 : Covered 84885103618 84889297922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_31 : Covered 84889297922 84893492226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
