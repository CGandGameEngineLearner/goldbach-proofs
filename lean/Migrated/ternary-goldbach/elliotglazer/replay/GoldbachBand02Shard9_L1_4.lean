import GoldbachBand02Common
import GoldbachBand02Shard9_L0_4
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_32 : Covered 20468982786 20473177090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_33 : Covered 20473177090 20477371394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_34 : Covered 20477371394 20481565698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_35 : Covered 20481565698 20485760002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_36 : Covered 20485760002 20489954306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_37 : Covered 20489954306 20494148610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_38 : Covered 20494148610 20498342914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_39 : Covered 20498342914 20502537218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
