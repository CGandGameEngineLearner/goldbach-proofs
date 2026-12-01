import Power10Common
import Power10Block06_L0_22
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15808 : Covered 8287944710 8292139014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15816 : Covered 8292139014 8296333318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15824 : Covered 8296333318 8300527622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15832 : Covered 8300527622 8304721926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15840 : Covered 8304721926 8308916230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15848 : Covered 8308916230 8313110534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15856 : Covered 8313110534 8317304838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15864 : Covered 8317304838 8321499142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
