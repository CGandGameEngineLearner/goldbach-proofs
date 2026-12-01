import Power10Common
import Power10Block02_L0_34
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6976 : Covered 3657433094 3661627398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6984 : Covered 3661627398 3665821702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6992 : Covered 3665821702 3670016006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7000 : Covered 3670016006 3674210310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7008 : Covered 3674210310 3678404614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7016 : Covered 3678404614 3682598918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7024 : Covered 3682598918 3686793222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7032 : Covered 3686793222 3690987526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
