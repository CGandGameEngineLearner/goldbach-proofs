import Power10Common
import Power10Block00_L0_30
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1920 : Covered 1006632966 1010827270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1928 : Covered 1010827270 1015021574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1936 : Covered 1015021574 1019215878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1944 : Covered 1019215878 1023410182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1952 : Covered 1023410182 1027604486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1960 : Covered 1027604486 1031798790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1968 : Covered 1031798790 1035993094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1976 : Covered 1035993094 1040187398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
