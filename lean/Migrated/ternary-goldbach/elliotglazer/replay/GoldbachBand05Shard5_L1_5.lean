import GoldbachBand05Common
import GoldbachBand05Shard5_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_40 : Covered 48956695554 48960889858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_41 : Covered 48960889858 48965084162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_42 : Covered 48965084162 48969278466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_43 : Covered 48969278466 48973472770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_44 : Covered 48973472770 48977667074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_45 : Covered 48977667074 48981861378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_46 : Covered 48981861378 48986055682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_47 : Covered 48986055682 48990249986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
