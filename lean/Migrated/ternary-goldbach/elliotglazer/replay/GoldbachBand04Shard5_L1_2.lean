import GoldbachBand04Common
import GoldbachBand04Shard5_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_16 : Covered 34360517634 34364711938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_17 : Covered 34364711938 34368906242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_18 : Covered 34368906242 34373100546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_19 : Covered 34373100546 34377294850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_20 : Covered 34377294850 34381489154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_21 : Covered 34381489154 34385683458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_22 : Covered 34385683458 34389877762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_23 : Covered 34389877762 34394072066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
