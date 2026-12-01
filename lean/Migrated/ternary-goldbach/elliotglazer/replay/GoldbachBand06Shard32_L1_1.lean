import GoldbachBand06Common
import GoldbachBand06Shard32_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_8 : Covered 84792828930 84797023234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_9 : Covered 84797023234 84801217538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_10 : Covered 84801217538 84805411842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_11 : Covered 84805411842 84809606146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_12 : Covered 84809606146 84813800450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_13 : Covered 84813800450 84817994754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_14 : Covered 84817994754 84822189058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_15 : Covered 84822189058 84826383362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
