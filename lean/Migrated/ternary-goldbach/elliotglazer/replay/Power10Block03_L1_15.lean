import Power10Common
import Power10Block03_L0_15
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8160 : Covered 4278190086 4282384390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8168 : Covered 4282384390 4286578694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8176 : Covered 4286578694 4290772998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8184 : Covered 4290772998 4294967302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8192 : Covered 4294967302 4299161606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8200 : Covered 4299161606 4303355910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8208 : Covered 4303355910 4307550214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8216 : Covered 4307550214 4311744518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
