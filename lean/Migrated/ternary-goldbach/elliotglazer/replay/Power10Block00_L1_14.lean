import Power10Common
import Power10Block00_L0_14
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part896 : Covered 469762054 473956358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part904 : Covered 473956358 478150662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part912 : Covered 478150662 482344966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part920 : Covered 482344966 486539270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part928 : Covered 486539270 490733574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part936 : Covered 490733574 494927878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part944 : Covered 494927878 499122182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part952 : Covered 499122182 503316486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
