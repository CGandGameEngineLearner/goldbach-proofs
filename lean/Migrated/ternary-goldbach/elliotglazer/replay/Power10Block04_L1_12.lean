import Power10Common
import Power10Block04_L0_12
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10368 : Covered 5435817990 5440012294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10376 : Covered 5440012294 5444206598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10384 : Covered 5444206598 5448400902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10392 : Covered 5448400902 5452595206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10400 : Covered 5452595206 5456789510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10408 : Covered 5456789510 5460983814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10416 : Covered 5460983814 5465178118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10424 : Covered 5465178118 5469372422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
