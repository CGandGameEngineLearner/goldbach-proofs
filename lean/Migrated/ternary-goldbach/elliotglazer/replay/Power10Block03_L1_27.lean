import Power10Common
import Power10Block03_L0_27
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8928 : Covered 4680843270 4685037574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8936 : Covered 4685037574 4689231878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8944 : Covered 4689231878 4693426182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8952 : Covered 4693426182 4697620486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8960 : Covered 4697620486 4701814790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8968 : Covered 4701814790 4706009094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8976 : Covered 4706009094 4710203398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8984 : Covered 4710203398 4714397702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
