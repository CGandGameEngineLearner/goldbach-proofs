import Power10Common
import Power10Block03_L0_14
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8096 : Covered 4244635654 4248829958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8104 : Covered 4248829958 4253024262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8112 : Covered 4253024262 4257218566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8120 : Covered 4257218566 4261412870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8128 : Covered 4261412870 4265607174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8136 : Covered 4265607174 4269801478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8144 : Covered 4269801478 4273995782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8152 : Covered 4273995782 4278190086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
