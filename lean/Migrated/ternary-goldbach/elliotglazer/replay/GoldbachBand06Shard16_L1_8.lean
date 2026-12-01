import GoldbachBand06Common
import GoldbachBand06Shard16_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_64 : Covered 76437775362 76441969666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_65 : Covered 76441969666 76446163970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_66 : Covered 76446163970 76450358274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_67 : Covered 76450358274 76454552578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_68 : Covered 76454552578 76458746882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_69 : Covered 76458746882 76462941186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_70 : Covered 76462941186 76467135490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_71 : Covered 76467135490 76471329794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
