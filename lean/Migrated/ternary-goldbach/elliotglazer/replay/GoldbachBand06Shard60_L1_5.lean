import GoldbachBand06Common
import GoldbachBand06Shard60_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr60_40 : Covered 99959432194 99963626498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_41 : Covered 99963626498 99967820802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_42 : Covered 99967820802 99972015106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_43 : Covered 99972015106 99976209410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_44 : Covered 99976209410 99980403714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_45 : Covered 99980403714 99984598018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_46 : Covered 99984598018 99988792322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_47 : Covered 99988792322 99992986626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
