import Power10Common
import Power10Block06_L0_15
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15360 : Covered 8053063686 8057257990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15368 : Covered 8057257990 8061452294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15376 : Covered 8061452294 8065646598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15384 : Covered 8065646598 8069840902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15392 : Covered 8069840902 8074035206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15400 : Covered 8074035206 8078229510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15408 : Covered 8078229510 8082423814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15416 : Covered 8082423814 8086618118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
