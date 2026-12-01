import Power10Common
import Power10Block04_L0_24
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11136 : Covered 5838471174 5842665478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11144 : Covered 5842665478 5846859782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11152 : Covered 5846859782 5851054086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11160 : Covered 5851054086 5855248390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11168 : Covered 5855248390 5859442694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11176 : Covered 5859442694 5863636998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11184 : Covered 5863636998 5867831302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11192 : Covered 5867831302 5872025606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
