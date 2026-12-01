import Power10Common
import Power10Block01_L0_19
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3616 : Covered 1895825414 1900019718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3624 : Covered 1900019718 1904214022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3632 : Covered 1904214022 1908408326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3640 : Covered 1908408326 1912602630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3648 : Covered 1912602630 1916796934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3656 : Covered 1916796934 1920991238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3664 : Covered 1920991238 1925185542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3672 : Covered 1925185542 1929379846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
