import Power10Common
import Power10Block03_L0_36
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9504 : Covered 4982833158 4987027462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9512 : Covered 4987027462 4991221766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9520 : Covered 4991221766 4995416070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9528 : Covered 4995416070 4999610374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9536 : Covered 4999610374 5003804678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9544 : Covered 5003804678 5007998982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9552 : Covered 5007998982 5012193286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9560 : Covered 5012193286 5016387590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
