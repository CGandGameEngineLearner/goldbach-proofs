import Power10Common
import Power10Block00_L0_12
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part768 : Covered 402653190 406847494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part776 : Covered 406847494 411041798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part784 : Covered 411041798 415236102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part792 : Covered 415236102 419430406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part800 : Covered 419430406 423624710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part808 : Covered 423624710 427819014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part816 : Covered 427819014 432013318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part824 : Covered 432013318 436207622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
