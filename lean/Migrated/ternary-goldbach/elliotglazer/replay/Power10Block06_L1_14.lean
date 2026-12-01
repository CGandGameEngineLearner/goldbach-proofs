import Power10Common
import Power10Block06_L0_14
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15296 : Covered 8019509254 8023703558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15304 : Covered 8023703558 8027897862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15312 : Covered 8027897862 8032092166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15320 : Covered 8032092166 8036286470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15328 : Covered 8036286470 8040480774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15336 : Covered 8040480774 8044675078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15344 : Covered 8044675078 8048869382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15352 : Covered 8048869382 8053063686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
