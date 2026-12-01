import Power10Common
import Power10Block01_L0_12
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3168 : Covered 1660944390 1665138694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3176 : Covered 1665138694 1669332998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3184 : Covered 1669332998 1673527302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3192 : Covered 1673527302 1677721606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3200 : Covered 1677721606 1681915910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3208 : Covered 1681915910 1686110214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3216 : Covered 1686110214 1690304518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3224 : Covered 1690304518 1694498822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
