import Power10Common
import Power10Block04_L0_18
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10752 : Covered 5637144582 5641338886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10760 : Covered 5641338886 5645533190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10768 : Covered 5645533190 5649727494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10776 : Covered 5649727494 5653921798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10784 : Covered 5653921798 5658116102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10792 : Covered 5658116102 5662310406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10800 : Covered 5662310406 5666504710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10808 : Covered 5666504710 5670699014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
