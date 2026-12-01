import Power10Common
import Power10Block07_L0_14
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17696 : Covered 9277800454 9281994758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17704 : Covered 9281994758 9286189062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17712 : Covered 9286189062 9290383366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17720 : Covered 9290383366 9294577670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17728 : Covered 9294577670 9298771974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17736 : Covered 9298771974 9302966278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17744 : Covered 9302966278 9307160582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17752 : Covered 9307160582 9311354886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
