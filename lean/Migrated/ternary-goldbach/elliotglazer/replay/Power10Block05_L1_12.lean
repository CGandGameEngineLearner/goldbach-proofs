import Power10Common
import Power10Block05_L0_12
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12768 : Covered 6694109190 6698303494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12776 : Covered 6698303494 6702497798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12784 : Covered 6702497798 6706692102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12792 : Covered 6706692102 6710886406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12800 : Covered 6710886406 6715080710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12808 : Covered 6715080710 6719275014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12816 : Covered 6719275014 6723469318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12824 : Covered 6723469318 6727663622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
