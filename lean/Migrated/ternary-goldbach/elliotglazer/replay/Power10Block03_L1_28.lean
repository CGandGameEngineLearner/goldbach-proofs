import Power10Common
import Power10Block03_L0_28
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8992 : Covered 4714397702 4718592006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9000 : Covered 4718592006 4722786310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9008 : Covered 4722786310 4726980614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9016 : Covered 4726980614 4731174918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9024 : Covered 4731174918 4735369222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9032 : Covered 4735369222 4739563526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9040 : Covered 4739563526 4743757830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9048 : Covered 4743757830 4747952134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
