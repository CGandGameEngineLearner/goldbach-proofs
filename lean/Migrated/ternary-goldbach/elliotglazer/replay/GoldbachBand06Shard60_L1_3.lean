import GoldbachBand06Common
import GoldbachBand06Shard60_L0_3
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr60_24 : Covered 99892323330 99896517634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_25 : Covered 99896517634 99900711938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_26 : Covered 99900711938 99904906242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_27 : Covered 99904906242 99909100546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_28 : Covered 99909100546 99913294850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_29 : Covered 99913294850 99917489154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_30 : Covered 99917489154 99921683458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_31 : Covered 99921683458 99925877762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
