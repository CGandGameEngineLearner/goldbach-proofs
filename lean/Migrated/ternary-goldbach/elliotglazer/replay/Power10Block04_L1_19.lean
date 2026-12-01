import Power10Common
import Power10Block04_L0_19
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10816 : Covered 5670699014 5674893318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10824 : Covered 5674893318 5679087622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10832 : Covered 5679087622 5683281926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10840 : Covered 5683281926 5687476230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10848 : Covered 5687476230 5691670534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10856 : Covered 5691670534 5695864838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10864 : Covered 5695864838 5700059142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10872 : Covered 5700059142 5704253446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
