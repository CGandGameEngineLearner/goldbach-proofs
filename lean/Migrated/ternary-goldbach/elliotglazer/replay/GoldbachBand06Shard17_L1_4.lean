import GoldbachBand06Common
import GoldbachBand06Shard17_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_32 : Covered 76840428546 76844622850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_33 : Covered 76844622850 76848817154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_34 : Covered 76848817154 76853011458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_35 : Covered 76853011458 76857205762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_36 : Covered 76857205762 76861400066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_37 : Covered 76861400066 76865594370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_38 : Covered 76865594370 76869788674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_39 : Covered 76869788674 76873982978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
