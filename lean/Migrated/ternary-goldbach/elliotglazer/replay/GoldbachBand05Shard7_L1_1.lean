import GoldbachBand05Common
import GoldbachBand05Shard7_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_8 : Covered 49896219650 49900413954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_9 : Covered 49900413954 49904608258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_10 : Covered 49904608258 49908802562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_11 : Covered 49908802562 49912996866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_12 : Covered 49912996866 49917191170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_13 : Covered 49917191170 49921385474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_14 : Covered 49921385474 49925579778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_15 : Covered 49925579778 49929774082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
