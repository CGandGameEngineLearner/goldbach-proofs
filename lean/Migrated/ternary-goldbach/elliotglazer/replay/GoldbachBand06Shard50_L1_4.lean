import GoldbachBand06Common
import GoldbachBand06Shard50_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr50_32 : Covered 94557168642 94561362946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_33 : Covered 94561362946 94565557250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_34 : Covered 94565557250 94569751554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_35 : Covered 94569751554 94573945858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_36 : Covered 94573945858 94578140162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_37 : Covered 94578140162 94582334466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_38 : Covered 94582334466 94586528770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_39 : Covered 94586528770 94590723074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
