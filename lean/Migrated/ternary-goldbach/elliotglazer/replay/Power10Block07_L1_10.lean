import Power10Common
import Power10Block07_L0_10
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17440 : Covered 9143582726 9147777030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17448 : Covered 9147777030 9151971334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17456 : Covered 9151971334 9156165638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17464 : Covered 9156165638 9160359942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17472 : Covered 9160359942 9164554246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17480 : Covered 9164554246 9168748550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17488 : Covered 9168748550 9172942854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17496 : Covered 9172942854 9177137158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
