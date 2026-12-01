import GoldbachBand06Common
import GoldbachBand06Shard8_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_0 : Covered 71874372610 71878566914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_1 : Covered 71878566914 71882761218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_2 : Covered 71882761218 71886955522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_3 : Covered 71886955522 71891149826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_4 : Covered 71891149826 71895344130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_5 : Covered 71895344130 71899538434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_6 : Covered 71899538434 71903732738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_7 : Covered 71903732738 71907927042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
