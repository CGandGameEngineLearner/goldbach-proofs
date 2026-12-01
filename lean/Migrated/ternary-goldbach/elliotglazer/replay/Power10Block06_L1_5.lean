import Power10Common
import Power10Block06_L0_5
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14720 : Covered 7717519366 7721713670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14728 : Covered 7721713670 7725907974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14736 : Covered 7725907974 7730102278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14744 : Covered 7730102278 7734296582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14752 : Covered 7734296582 7738490886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14760 : Covered 7738490886 7742685190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14768 : Covered 7742685190 7746879494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14776 : Covered 7746879494 7751073798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
