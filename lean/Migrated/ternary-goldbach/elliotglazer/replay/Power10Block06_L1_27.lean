import Power10Common
import Power10Block06_L0_27
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16128 : Covered 8455716870 8459911174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16136 : Covered 8459911174 8464105478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16144 : Covered 8464105478 8468299782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16152 : Covered 8468299782 8472494086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16160 : Covered 8472494086 8476688390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16168 : Covered 8476688390 8480882694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16176 : Covered 8480882694 8485076998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16184 : Covered 8485076998 8489271302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
