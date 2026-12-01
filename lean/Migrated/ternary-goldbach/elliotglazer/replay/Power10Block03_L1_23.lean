import Power10Common
import Power10Block03_L0_23
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8672 : Covered 4546625542 4550819846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8680 : Covered 4550819846 4555014150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8688 : Covered 4555014150 4559208454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8696 : Covered 4559208454 4563402758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8704 : Covered 4563402758 4567597062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8712 : Covered 4567597062 4571791366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8720 : Covered 4571791366 4575985670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8728 : Covered 4575985670 4580179974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
