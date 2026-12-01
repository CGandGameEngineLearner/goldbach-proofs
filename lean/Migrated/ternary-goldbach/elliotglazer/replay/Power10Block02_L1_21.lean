import Power10Common
import Power10Block02_L0_21
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6144 : Covered 3221225478 3225419782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6152 : Covered 3225419782 3229614086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6160 : Covered 3229614086 3233808390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6168 : Covered 3233808390 3238002694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6176 : Covered 3238002694 3242196998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6184 : Covered 3242196998 3246391302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6192 : Covered 3246391302 3250585606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6200 : Covered 3250585606 3254779910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
