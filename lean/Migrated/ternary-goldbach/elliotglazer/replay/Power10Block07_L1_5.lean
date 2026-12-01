import Power10Common
import Power10Block07_L0_5
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17120 : Covered 8975810566 8980004870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17128 : Covered 8980004870 8984199174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17136 : Covered 8984199174 8988393478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17144 : Covered 8988393478 8992587782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17152 : Covered 8992587782 8996782086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17160 : Covered 8996782086 9000976390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17168 : Covered 9000976390 9005170694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17176 : Covered 9005170694 9009364998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
