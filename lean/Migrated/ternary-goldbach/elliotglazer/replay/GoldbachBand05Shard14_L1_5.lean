import GoldbachBand05Common
import GoldbachBand05Shard14_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_40 : Covered 53788533762 53792728066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_41 : Covered 53792728066 53796922370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_42 : Covered 53796922370 53801116674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_43 : Covered 53801116674 53805310978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_44 : Covered 53805310978 53809505282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_45 : Covered 53809505282 53813699586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_46 : Covered 53813699586 53817893890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_47 : Covered 53817893890 53822088194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
