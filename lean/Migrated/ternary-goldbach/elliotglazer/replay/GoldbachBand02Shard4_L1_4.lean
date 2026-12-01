import GoldbachBand02Common
import GoldbachBand02Shard4_L0_4
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_32 : Covered 17784628226 17788822530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_33 : Covered 17788822530 17793016834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_34 : Covered 17793016834 17797211138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_35 : Covered 17797211138 17801405442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_36 : Covered 17801405442 17805599746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_37 : Covered 17805599746 17809794050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_38 : Covered 17809794050 17813988354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_39 : Covered 17813988354 17818182658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
