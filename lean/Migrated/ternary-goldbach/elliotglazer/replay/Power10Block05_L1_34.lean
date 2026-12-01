import Power10Common
import Power10Block05_L0_34
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14176 : Covered 7432306694 7436500998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14184 : Covered 7436500998 7440695302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14192 : Covered 7440695302 7444889606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14200 : Covered 7444889606 7449083910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14208 : Covered 7449083910 7453278214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14216 : Covered 7453278214 7457472518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14224 : Covered 7457472518 7461666822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14232 : Covered 7461666822 7465861126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
