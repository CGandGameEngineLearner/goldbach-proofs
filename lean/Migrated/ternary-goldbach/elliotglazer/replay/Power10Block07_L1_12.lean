import Power10Common
import Power10Block07_L0_12
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17568 : Covered 9210691590 9214885894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17576 : Covered 9214885894 9219080198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17584 : Covered 9219080198 9223274502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17592 : Covered 9223274502 9227468806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17600 : Covered 9227468806 9231663110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17608 : Covered 9231663110 9235857414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17616 : Covered 9235857414 9240051718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17624 : Covered 9240051718 9244246022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
