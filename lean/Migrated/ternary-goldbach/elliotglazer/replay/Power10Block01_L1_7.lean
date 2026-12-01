import Power10Common
import Power10Block01_L0_7
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2848 : Covered 1493172230 1497366534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2856 : Covered 1497366534 1501560838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2864 : Covered 1501560838 1505755142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2872 : Covered 1505755142 1509949446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2880 : Covered 1509949446 1514143750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2888 : Covered 1514143750 1518338054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2896 : Covered 1518338054 1522532358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2904 : Covered 1522532358 1526726662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
