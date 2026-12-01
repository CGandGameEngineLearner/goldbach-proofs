import GoldbachBand06Common
import GoldbachBand06Shard15_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_32 : Covered 75766686722 75770881026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_33 : Covered 75770881026 75775075330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_34 : Covered 75775075330 75779269634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_35 : Covered 75779269634 75783463938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_36 : Covered 75783463938 75787658242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_37 : Covered 75787658242 75791852546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_38 : Covered 75791852546 75796046850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_39 : Covered 75796046850 75800241154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
