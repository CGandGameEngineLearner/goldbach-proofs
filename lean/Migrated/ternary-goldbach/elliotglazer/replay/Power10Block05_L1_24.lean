import Power10Common
import Power10Block05_L0_24
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13536 : Covered 7096762374 7100956678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13544 : Covered 7100956678 7105150982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13552 : Covered 7105150982 7109345286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13560 : Covered 7109345286 7113539590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13568 : Covered 7113539590 7117733894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13576 : Covered 7117733894 7121928198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13584 : Covered 7121928198 7126122502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13592 : Covered 7126122502 7130316806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
