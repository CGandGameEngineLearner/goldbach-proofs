import Power10Common
import Power10Block07_L0_8
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17312 : Covered 9076473862 9080668166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17320 : Covered 9080668166 9084862470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17328 : Covered 9084862470 9089056774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17336 : Covered 9089056774 9093251078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17344 : Covered 9093251078 9097445382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17352 : Covered 9097445382 9101639686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17360 : Covered 9101639686 9105833990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17368 : Covered 9105833990 9110028294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
