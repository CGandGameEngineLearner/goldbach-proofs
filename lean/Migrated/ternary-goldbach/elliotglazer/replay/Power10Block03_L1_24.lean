import Power10Common
import Power10Block03_L0_24
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8736 : Covered 4580179974 4584374278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8744 : Covered 4584374278 4588568582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8752 : Covered 4588568582 4592762886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8760 : Covered 4592762886 4596957190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8768 : Covered 4596957190 4601151494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8776 : Covered 4601151494 4605345798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8784 : Covered 4605345798 4609540102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8792 : Covered 4609540102 4613734406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
