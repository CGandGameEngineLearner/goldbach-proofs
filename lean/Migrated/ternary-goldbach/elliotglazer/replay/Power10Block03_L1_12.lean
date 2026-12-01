import Power10Common
import Power10Block03_L0_12
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7968 : Covered 4177526790 4181721094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7976 : Covered 4181721094 4185915398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7984 : Covered 4185915398 4190109702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7992 : Covered 4190109702 4194304006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8000 : Covered 4194304006 4198498310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8008 : Covered 4198498310 4202692614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8016 : Covered 4202692614 4206886918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8024 : Covered 4206886918 4211081222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
