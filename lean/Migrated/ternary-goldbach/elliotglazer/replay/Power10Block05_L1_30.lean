import Power10Common
import Power10Block05_L0_30
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13920 : Covered 7298088966 7302283270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13928 : Covered 7302283270 7306477574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13936 : Covered 7306477574 7310671878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13944 : Covered 7310671878 7314866182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13952 : Covered 7314866182 7319060486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13960 : Covered 7319060486 7323254790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13968 : Covered 7323254790 7327449094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13976 : Covered 7327449094 7331643398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
