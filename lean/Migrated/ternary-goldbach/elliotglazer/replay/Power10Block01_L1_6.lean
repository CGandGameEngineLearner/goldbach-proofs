import Power10Common
import Power10Block01_L0_6
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2784 : Covered 1459617798 1463812102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2792 : Covered 1463812102 1468006406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2800 : Covered 1468006406 1472200710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2808 : Covered 1472200710 1476395014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2816 : Covered 1476395014 1480589318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2824 : Covered 1480589318 1484783622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2832 : Covered 1484783622 1488977926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2840 : Covered 1488977926 1493172230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
