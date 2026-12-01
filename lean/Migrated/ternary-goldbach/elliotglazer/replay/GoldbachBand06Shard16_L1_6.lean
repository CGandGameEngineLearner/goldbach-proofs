import GoldbachBand06Common
import GoldbachBand06Shard16_L0_6
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_48 : Covered 76370666498 76374860802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_49 : Covered 76374860802 76379055106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_49 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_50 : Covered 76379055106 76383249410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_50 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_51 : Covered 76383249410 76387443714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_51 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_52 : Covered 76387443714 76391638018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_52 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_53 : Covered 76391638018 76395832322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_53 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_54 : Covered 76395832322 76400026626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_54 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_55 : Covered 76400026626 76404220930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_55 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
