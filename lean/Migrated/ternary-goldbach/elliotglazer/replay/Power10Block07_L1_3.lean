import Power10Common
import Power10Block07_L0_3
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16992 : Covered 8908701702 8912896006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17000 : Covered 8912896006 8917090310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17008 : Covered 8917090310 8921284614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17016 : Covered 8921284614 8925478918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17024 : Covered 8925478918 8929673222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17032 : Covered 8929673222 8933867526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17040 : Covered 8933867526 8938061830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17048 : Covered 8938061830 8942256134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
