import Power10Common
import Power10Block06_L0_4
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14656 : Covered 7683964934 7688159238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14664 : Covered 7688159238 7692353542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14672 : Covered 7692353542 7696547846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14680 : Covered 7696547846 7700742150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14688 : Covered 7700742150 7704936454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14696 : Covered 7704936454 7709130758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14704 : Covered 7709130758 7713325062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14712 : Covered 7713325062 7717519366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
