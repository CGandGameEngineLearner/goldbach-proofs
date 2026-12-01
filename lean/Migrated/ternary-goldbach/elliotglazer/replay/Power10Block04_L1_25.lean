import Power10Common
import Power10Block04_L0_25
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11200 : Covered 5872025606 5876219910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11208 : Covered 5876219910 5880414214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11216 : Covered 5880414214 5884608518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11224 : Covered 5884608518 5888802822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11232 : Covered 5888802822 5892997126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11240 : Covered 5892997126 5897191430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11248 : Covered 5897191430 5901385734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11256 : Covered 5901385734 5905580038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
