import GoldbachBand02Common
import GoldbachBand02Shard6_L0_0
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_0 : Covered 18724152322 18728346626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_1 : Covered 18728346626 18732540930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_2 : Covered 18732540930 18736735234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_3 : Covered 18736735234 18740929538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_4 : Covered 18740929538 18745123842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_5 : Covered 18745123842 18749318146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_6 : Covered 18749318146 18753512450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_7 : Covered 18753512450 18757706754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
