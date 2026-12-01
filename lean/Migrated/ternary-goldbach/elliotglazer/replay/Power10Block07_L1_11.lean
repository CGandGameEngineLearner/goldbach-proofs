import Power10Common
import Power10Block07_L0_11
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17504 : Covered 9177137158 9181331462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17512 : Covered 9181331462 9185525766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17520 : Covered 9185525766 9189720070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17528 : Covered 9189720070 9193914374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17536 : Covered 9193914374 9198108678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17544 : Covered 9198108678 9202302982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17552 : Covered 9202302982 9206497286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17560 : Covered 9206497286 9210691590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
