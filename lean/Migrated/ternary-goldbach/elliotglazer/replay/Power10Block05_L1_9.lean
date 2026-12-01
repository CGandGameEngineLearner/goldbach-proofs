import Power10Common
import Power10Block05_L0_9
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12576 : Covered 6593445894 6597640198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12584 : Covered 6597640198 6601834502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12592 : Covered 6601834502 6606028806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12600 : Covered 6606028806 6610223110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12608 : Covered 6610223110 6614417414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12616 : Covered 6614417414 6618611718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12624 : Covered 6618611718 6622806022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12632 : Covered 6622806022 6627000326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
