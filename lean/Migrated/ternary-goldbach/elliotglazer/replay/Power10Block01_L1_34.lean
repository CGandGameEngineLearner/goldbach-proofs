import Power10Common
import Power10Block01_L0_34
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4576 : Covered 2399141894 2403336198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4584 : Covered 2403336198 2407530502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4592 : Covered 2407530502 2411724806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4600 : Covered 2411724806 2415919110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4608 : Covered 2415919110 2420113414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4616 : Covered 2420113414 2424307718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4624 : Covered 2424307718 2428502022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4632 : Covered 2428502022 2432696326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
