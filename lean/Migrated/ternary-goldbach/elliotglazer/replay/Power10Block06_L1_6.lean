import Power10Common
import Power10Block06_L0_6
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14784 : Covered 7751073798 7755268102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14792 : Covered 7755268102 7759462406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14800 : Covered 7759462406 7763656710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14808 : Covered 7763656710 7767851014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14816 : Covered 7767851014 7772045318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14824 : Covered 7772045318 7776239622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14832 : Covered 7776239622 7780433926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14840 : Covered 7780433926 7784628230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
