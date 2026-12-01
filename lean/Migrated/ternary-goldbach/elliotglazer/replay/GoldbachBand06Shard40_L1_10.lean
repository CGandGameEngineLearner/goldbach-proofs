import GoldbachBand06Common
import GoldbachBand06Shard40_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr40_80 : Covered 89389786114 89393980418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_81 : Covered 89393980418 89398174722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_82 : Covered 89398174722 89402369026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_83 : Covered 89402369026 89406563330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_84 : Covered 89406563330 89410757634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_85 : Covered 89410757634 89414951938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_86 : Covered 89414951938 89419146242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_87 : Covered 89419146242 89423340546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
