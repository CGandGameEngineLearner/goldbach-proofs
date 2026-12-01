import GoldbachBand06Common
import GoldbachBand06Shard32_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_16 : Covered 84826383362 84830577666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_17 : Covered 84830577666 84834771970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_18 : Covered 84834771970 84838966274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_19 : Covered 84838966274 84843160578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_20 : Covered 84843160578 84847354882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_21 : Covered 84847354882 84851549186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_22 : Covered 84851549186 84855743490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_23 : Covered 84855743490 84859937794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
