import GoldbachBand03Common
import GoldbachBand03Shard7_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_64 : Covered 25971909634 25976103938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_65 : Covered 25976103938 25980298242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_66 : Covered 25980298242 25984492546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_67 : Covered 25984492546 25988686850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_68 : Covered 25988686850 25992881154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_69 : Covered 25992881154 25997075458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_70 : Covered 25997075458 26001269762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_71 : Covered 26001269762 26005464066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
