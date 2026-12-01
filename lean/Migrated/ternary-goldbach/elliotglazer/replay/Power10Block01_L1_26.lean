import Power10Common
import Power10Block01_L0_26
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4064 : Covered 2130706438 2134900742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4072 : Covered 2134900742 2139095046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4080 : Covered 2139095046 2143289350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4088 : Covered 2143289350 2147483654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4096 : Covered 2147483654 2151677958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4104 : Covered 2151677958 2155872262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4112 : Covered 2155872262 2160066566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4120 : Covered 2160066566 2164260870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
