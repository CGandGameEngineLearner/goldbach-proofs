import GoldbachBand05Common
import GoldbachBand05Shard10_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_40 : Covered 51641050114 51645244418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_41 : Covered 51645244418 51649438722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_42 : Covered 51649438722 51653633026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_43 : Covered 51653633026 51657827330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_44 : Covered 51657827330 51662021634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_45 : Covered 51662021634 51666215938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_46 : Covered 51666215938 51670410242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_47 : Covered 51670410242 51674604546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
