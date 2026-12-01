import Power10Common
import Power10Block04_L0_17
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10688 : Covered 5603590150 5607784454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10696 : Covered 5607784454 5611978758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10704 : Covered 5611978758 5616173062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10712 : Covered 5616173062 5620367366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10720 : Covered 5620367366 5624561670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10728 : Covered 5624561670 5628755974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10736 : Covered 5628755974 5632950278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10744 : Covered 5632950278 5637144582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
