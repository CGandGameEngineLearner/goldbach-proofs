import Power10Common
import Power10Block07_L0_27
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18528 : Covered 9714008070 9718202374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18536 : Covered 9718202374 9722396678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18544 : Covered 9722396678 9726590982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18552 : Covered 9726590982 9730785286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18560 : Covered 9730785286 9734979590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18568 : Covered 9734979590 9739173894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18576 : Covered 9739173894 9743368198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18584 : Covered 9743368198 9747562502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
