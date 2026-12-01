import Power10Common
import Power10Block00_L0_25
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1600 : Covered 838860806 843055110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1608 : Covered 843055110 847249414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1616 : Covered 847249414 851443718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1624 : Covered 851443718 855638022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1632 : Covered 855638022 859832326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1640 : Covered 859832326 864026630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1648 : Covered 864026630 868220934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1656 : Covered 868220934 872415238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
