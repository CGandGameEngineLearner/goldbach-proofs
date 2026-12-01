import GoldbachBand05Common
import GoldbachBand05Shard8_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_40 : Covered 50567308290 50571502594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_41 : Covered 50571502594 50575696898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_42 : Covered 50575696898 50579891202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_43 : Covered 50579891202 50584085506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_44 : Covered 50584085506 50588279810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_45 : Covered 50588279810 50592474114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_46 : Covered 50592474114 50596668418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_47 : Covered 50596668418 50600862722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
