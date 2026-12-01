import GoldbachBand05Common
import GoldbachBand05Shard16_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_16 : Covered 54761612290 54765806594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_17 : Covered 54765806594 54770000898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_18 : Covered 54770000898 54774195202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_19 : Covered 54774195202 54778389506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_20 : Covered 54778389506 54782583810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_21 : Covered 54782583810 54786778114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_22 : Covered 54786778114 54790972418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_23 : Covered 54790972418 54795166722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
