import GoldbachBand02Common
import GoldbachBand02Shard7_L0_2
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_16 : Covered 19328132098 19332326402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_17 : Covered 19332326402 19336520706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_18 : Covered 19336520706 19340715010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_19 : Covered 19340715010 19344909314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_20 : Covered 19344909314 19349103618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_21 : Covered 19349103618 19353297922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_22 : Covered 19353297922 19357492226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_23 : Covered 19357492226 19361686530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
