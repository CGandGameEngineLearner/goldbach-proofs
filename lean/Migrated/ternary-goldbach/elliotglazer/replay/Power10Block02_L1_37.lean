import Power10Common
import Power10Block02_L0_37
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7168 : Covered 3758096390 3762290694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7176 : Covered 3762290694 3766484998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7184 : Covered 3766484998 3770679302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7192 : Covered 3770679302 3774873606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end SmallGoldbach.Power10
