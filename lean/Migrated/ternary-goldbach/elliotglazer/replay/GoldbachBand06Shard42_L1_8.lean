import GoldbachBand06Common
import GoldbachBand06Shard42_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr42_64 : Covered 90396419074 90400613378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_65 : Covered 90400613378 90404807682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_66 : Covered 90404807682 90409001986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_67 : Covered 90409001986 90413196290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_68 : Covered 90413196290 90417390594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_69 : Covered 90417390594 90421584898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_70 : Covered 90421584898 90425779202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_71 : Covered 90425779202 90429973506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
