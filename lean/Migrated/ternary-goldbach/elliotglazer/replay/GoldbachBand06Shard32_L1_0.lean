import GoldbachBand06Common
import GoldbachBand06Shard32_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_0 : Covered 84759274498 84763468802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_1 : Covered 84763468802 84767663106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_2 : Covered 84767663106 84771857410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_3 : Covered 84771857410 84776051714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_4 : Covered 84776051714 84780246018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_5 : Covered 84780246018 84784440322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_6 : Covered 84784440322 84788634626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_7 : Covered 84788634626 84792828930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
