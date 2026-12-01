import Power10Common
import Power10Block07_L0_16
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17824 : Covered 9344909318 9349103622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17832 : Covered 9349103622 9353297926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17840 : Covered 9353297926 9357492230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17848 : Covered 9357492230 9361686534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17856 : Covered 9361686534 9365880838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17864 : Covered 9365880838 9370075142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17872 : Covered 9370075142 9374269446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17880 : Covered 9374269446 9378463750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
