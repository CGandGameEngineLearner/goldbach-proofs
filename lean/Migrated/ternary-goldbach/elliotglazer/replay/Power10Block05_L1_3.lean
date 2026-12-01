import Power10Common
import Power10Block05_L0_3
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12192 : Covered 6392119302 6396313606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12200 : Covered 6396313606 6400507910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12208 : Covered 6400507910 6404702214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12216 : Covered 6404702214 6408896518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12224 : Covered 6408896518 6413090822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12232 : Covered 6413090822 6417285126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12240 : Covered 6417285126 6421479430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12248 : Covered 6421479430 6425673734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
