import GoldbachBand01Common
import GoldbachBand01Shard4_L0_8
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_64 : Covered 13623878658 13628072962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_65 : Covered 13628072962 13632267266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_66 : Covered 13632267266 13636461570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_67 : Covered 13636461570 13640655874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_68 : Covered 13640655874 13644850178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_69 : Covered 13644850178 13649044482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_70 : Covered 13649044482 13653238786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_71 : Covered 13653238786 13657433090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
