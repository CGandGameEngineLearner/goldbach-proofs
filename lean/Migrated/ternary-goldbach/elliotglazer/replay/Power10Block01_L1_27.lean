import Power10Common
import Power10Block01_L0_27
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4128 : Covered 2164260870 2168455174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4136 : Covered 2168455174 2172649478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4144 : Covered 2172649478 2176843782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4152 : Covered 2176843782 2181038086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4160 : Covered 2181038086 2185232390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4168 : Covered 2185232390 2189426694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4176 : Covered 2189426694 2193620998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4184 : Covered 2193620998 2197815302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
