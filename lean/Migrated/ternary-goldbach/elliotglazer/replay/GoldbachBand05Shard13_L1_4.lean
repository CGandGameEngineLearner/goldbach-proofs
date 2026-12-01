import GoldbachBand05Common
import GoldbachBand05Shard13_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_32 : Covered 53218108418 53222302722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_33 : Covered 53222302722 53226497026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_34 : Covered 53226497026 53230691330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_35 : Covered 53230691330 53234885634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_36 : Covered 53234885634 53239079938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_37 : Covered 53239079938 53243274242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_38 : Covered 53243274242 53247468546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_39 : Covered 53247468546 53251662850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
