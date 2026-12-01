import Power10Common
import Power10Block02_L0_0
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4800 : Covered 2516582406 2520776710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4808 : Covered 2520776710 2524971014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4816 : Covered 2524971014 2529165318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4824 : Covered 2529165318 2533359622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4832 : Covered 2533359622 2537553926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4840 : Covered 2537553926 2541748230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4848 : Covered 2541748230 2545942534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4856 : Covered 2545942534 2550136838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
