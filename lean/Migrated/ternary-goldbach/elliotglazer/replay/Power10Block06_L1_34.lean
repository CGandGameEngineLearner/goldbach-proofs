import Power10Common
import Power10Block06_L0_34
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16576 : Covered 8690597894 8694792198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16584 : Covered 8694792198 8698986502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16592 : Covered 8698986502 8703180806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16600 : Covered 8703180806 8707375110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16608 : Covered 8707375110 8711569414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16616 : Covered 8711569414 8715763718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16624 : Covered 8715763718 8719958022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16632 : Covered 8719958022 8724152326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
