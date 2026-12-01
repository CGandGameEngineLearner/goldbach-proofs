import Power10Common
import Power10Block02_L0_15
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5760 : Covered 3019898886 3024093190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5768 : Covered 3024093190 3028287494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5776 : Covered 3028287494 3032481798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5784 : Covered 3032481798 3036676102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5792 : Covered 3036676102 3040870406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5800 : Covered 3040870406 3045064710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5808 : Covered 3045064710 3049259014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5816 : Covered 3049259014 3053453318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
