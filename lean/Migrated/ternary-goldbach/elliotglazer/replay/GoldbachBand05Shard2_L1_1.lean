import GoldbachBand05Common
import GoldbachBand05Shard2_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_8 : Covered 47211865090 47216059394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_9 : Covered 47216059394 47220253698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_10 : Covered 47220253698 47224448002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_11 : Covered 47224448002 47228642306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_12 : Covered 47228642306 47232836610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_13 : Covered 47232836610 47237030914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_14 : Covered 47237030914 47241225218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_15 : Covered 47241225218 47245419522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
