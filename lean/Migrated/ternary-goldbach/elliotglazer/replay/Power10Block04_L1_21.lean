import Power10Common
import Power10Block04_L0_21
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10944 : Covered 5737807878 5742002182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10952 : Covered 5742002182 5746196486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10960 : Covered 5746196486 5750390790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10968 : Covered 5750390790 5754585094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10976 : Covered 5754585094 5758779398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10984 : Covered 5758779398 5762973702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10992 : Covered 5762973702 5767168006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11000 : Covered 5767168006 5771362310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
