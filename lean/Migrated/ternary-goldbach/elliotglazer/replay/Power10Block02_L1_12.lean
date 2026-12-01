import Power10Common
import Power10Block02_L0_12
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5568 : Covered 2919235590 2923429894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5576 : Covered 2923429894 2927624198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5584 : Covered 2927624198 2931818502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5592 : Covered 2931818502 2936012806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5600 : Covered 2936012806 2940207110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5608 : Covered 2940207110 2944401414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5616 : Covered 2944401414 2948595718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5624 : Covered 2948595718 2952790022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
