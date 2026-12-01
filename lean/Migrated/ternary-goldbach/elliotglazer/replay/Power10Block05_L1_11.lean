import Power10Common
import Power10Block05_L0_11
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12704 : Covered 6660554758 6664749062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12712 : Covered 6664749062 6668943366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12720 : Covered 6668943366 6673137670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12728 : Covered 6673137670 6677331974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12736 : Covered 6677331974 6681526278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12744 : Covered 6681526278 6685720582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12752 : Covered 6685720582 6689914886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12760 : Covered 6689914886 6694109190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
