import Power10Common
import Power10Block03_L0_5
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7520 : Covered 3942645766 3946840070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7528 : Covered 3946840070 3951034374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7536 : Covered 3951034374 3955228678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7544 : Covered 3955228678 3959422982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7552 : Covered 3959422982 3963617286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7560 : Covered 3963617286 3967811590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7568 : Covered 3967811590 3972005894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7576 : Covered 3972005894 3976200198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
