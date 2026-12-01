import Power10Common
import Power10Block04_L0_2
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9728 : Covered 5100273670 5104467974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9736 : Covered 5104467974 5108662278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9744 : Covered 5108662278 5112856582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9752 : Covered 5112856582 5117050886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9760 : Covered 5117050886 5121245190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9768 : Covered 5121245190 5125439494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9776 : Covered 5125439494 5129633798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9784 : Covered 5129633798 5133828102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
