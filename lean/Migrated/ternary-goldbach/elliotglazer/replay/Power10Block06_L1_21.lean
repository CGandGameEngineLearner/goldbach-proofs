import Power10Common
import Power10Block06_L0_21
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15744 : Covered 8254390278 8258584582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15752 : Covered 8258584582 8262778886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15760 : Covered 8262778886 8266973190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15768 : Covered 8266973190 8271167494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15776 : Covered 8271167494 8275361798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15784 : Covered 8275361798 8279556102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15792 : Covered 8279556102 8283750406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15800 : Covered 8283750406 8287944710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
