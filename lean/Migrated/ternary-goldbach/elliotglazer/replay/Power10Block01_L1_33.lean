import Power10Common
import Power10Block01_L0_33
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4512 : Covered 2365587462 2369781766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4520 : Covered 2369781766 2373976070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4528 : Covered 2373976070 2378170374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4536 : Covered 2378170374 2382364678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4544 : Covered 2382364678 2386558982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4552 : Covered 2386558982 2390753286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4560 : Covered 2390753286 2394947590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4568 : Covered 2394947590 2399141894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
