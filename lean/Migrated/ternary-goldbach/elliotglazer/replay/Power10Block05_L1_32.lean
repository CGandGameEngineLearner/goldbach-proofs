import Power10Common
import Power10Block05_L0_32
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14048 : Covered 7365197830 7369392134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14056 : Covered 7369392134 7373586438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14064 : Covered 7373586438 7377780742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14072 : Covered 7377780742 7381975046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14080 : Covered 7381975046 7386169350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14088 : Covered 7386169350 7390363654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14096 : Covered 7390363654 7394557958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14104 : Covered 7394557958 7398752262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
