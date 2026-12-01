import Power10Common
import Power10Block00_L0_0
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part0 : Covered 6 4194310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows0
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8 : Covered 4194310 8388614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16 : Covered 8388614 12582918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part24 : Covered 12582918 16777222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows24
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part32 : Covered 16777222 20971526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows32
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part40 : Covered 20971526 25165830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows40
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part48 : Covered 25165830 29360134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows48
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part56 : Covered 29360134 33554438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows56
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
