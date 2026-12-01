import GoldbachBand06Common
import GoldbachBand06Shard60_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr60_80 : Covered 100127204354 100131398658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_81 : Covered 100131398658 100135592962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_82 : Covered 100135592962 100139787266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_83 : Covered 100139787266 100143981570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_84 : Covered 100143981570 100148175874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_85 : Covered 100148175874 100152370178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_86 : Covered 100152370178 100156564482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_87 : Covered 100156564482 100160758786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
