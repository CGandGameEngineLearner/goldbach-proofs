import GoldbachBand02Common
import GoldbachBand02Shard2_L0_8
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_64 : Covered 16845104130 16849298434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_65 : Covered 16849298434 16853492738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_66 : Covered 16853492738 16857687042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_67 : Covered 16857687042 16861881346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_68 : Covered 16861881346 16866075650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_69 : Covered 16866075650 16870269954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_70 : Covered 16870269954 16874464258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_71 : Covered 16874464258 16878658562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
