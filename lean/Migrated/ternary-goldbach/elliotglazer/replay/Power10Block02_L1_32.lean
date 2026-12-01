import Power10Common
import Power10Block02_L0_32
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6848 : Covered 3590324230 3594518534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6856 : Covered 3594518534 3598712838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6864 : Covered 3598712838 3602907142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6872 : Covered 3602907142 3607101446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6880 : Covered 3607101446 3611295750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6888 : Covered 3611295750 3615490054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6896 : Covered 3615490054 3619684358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6904 : Covered 3619684358 3623878662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
