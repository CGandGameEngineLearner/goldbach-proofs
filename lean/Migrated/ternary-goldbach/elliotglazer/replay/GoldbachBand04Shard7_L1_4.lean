import GoldbachBand04Common
import GoldbachBand04Shard7_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_32 : Covered 35501368322 35505562626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_33 : Covered 35505562626 35509756930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_34 : Covered 35509756930 35513951234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_35 : Covered 35513951234 35518145538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_36 : Covered 35518145538 35522339842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_37 : Covered 35522339842 35526534146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_38 : Covered 35526534146 35530728450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_39 : Covered 35530728450 35534922754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
