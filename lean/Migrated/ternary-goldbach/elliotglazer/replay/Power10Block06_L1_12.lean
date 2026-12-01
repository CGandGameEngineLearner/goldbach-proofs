import Power10Common
import Power10Block06_L0_12
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15168 : Covered 7952400390 7956594694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15176 : Covered 7956594694 7960788998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15184 : Covered 7960788998 7964983302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15192 : Covered 7964983302 7969177606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15200 : Covered 7969177606 7973371910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15208 : Covered 7973371910 7977566214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15216 : Covered 7977566214 7981760518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15224 : Covered 7981760518 7985954822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
