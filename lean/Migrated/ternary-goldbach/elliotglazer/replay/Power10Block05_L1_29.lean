import Power10Common
import Power10Block05_L0_29
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13856 : Covered 7264534534 7268728838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13864 : Covered 7268728838 7272923142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13872 : Covered 7272923142 7277117446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13880 : Covered 7277117446 7281311750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13888 : Covered 7281311750 7285506054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13896 : Covered 7285506054 7289700358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13904 : Covered 7289700358 7293894662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13912 : Covered 7293894662 7298088966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
