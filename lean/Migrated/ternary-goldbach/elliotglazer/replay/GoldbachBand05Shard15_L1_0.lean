import GoldbachBand05Common
import GoldbachBand05Shard15_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_0 : Covered 54157632514 54161826818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_1 : Covered 54161826818 54166021122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_2 : Covered 54166021122 54170215426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_3 : Covered 54170215426 54174409730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_4 : Covered 54174409730 54178604034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_5 : Covered 54178604034 54182798338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_6 : Covered 54182798338 54186992642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_7 : Covered 54186992642 54191186946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
