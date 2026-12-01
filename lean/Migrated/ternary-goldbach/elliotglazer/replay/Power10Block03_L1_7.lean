import Power10Common
import Power10Block03_L0_7
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7648 : Covered 4009754630 4013948934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7656 : Covered 4013948934 4018143238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7664 : Covered 4018143238 4022337542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7672 : Covered 4022337542 4026531846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7680 : Covered 4026531846 4030726150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7688 : Covered 4030726150 4034920454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7696 : Covered 4034920454 4039114758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7704 : Covered 4039114758 4043309062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
