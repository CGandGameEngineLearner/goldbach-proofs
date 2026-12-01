import Power10Common
import Power10Block07_L0_34
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18976 : Covered 9948889094 9953083398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18984 : Covered 9953083398 9957277702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18992 : Covered 9957277702 9961472006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part19000 : Covered 9961472006 9965666310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows19000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part19008 : Covered 9965666310 9969860614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows19008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part19016 : Covered 9969860614 9974054918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows19016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part19024 : Covered 9974054918 9978249222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows19024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part19032 : Covered 9978249222 9982443526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows19032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
