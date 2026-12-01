import Power10Common
import Power10Block07_L0_15
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17760 : Covered 9311354886 9315549190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17768 : Covered 9315549190 9319743494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17776 : Covered 9319743494 9323937798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17784 : Covered 9323937798 9328132102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17792 : Covered 9328132102 9332326406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17800 : Covered 9332326406 9336520710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17808 : Covered 9336520710 9340715014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17816 : Covered 9340715014 9344909318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
