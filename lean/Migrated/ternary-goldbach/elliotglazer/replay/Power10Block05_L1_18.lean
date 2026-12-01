import Power10Common
import Power10Block05_L0_18
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13152 : Covered 6895435782 6899630086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13160 : Covered 6899630086 6903824390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13168 : Covered 6903824390 6908018694 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13168
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13176 : Covered 6908018694 6912212998 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13176
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13184 : Covered 6912212998 6916407302 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13184
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13192 : Covered 6916407302 6920601606 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13192
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13200 : Covered 6920601606 6924795910 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13200
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13208 : Covered 6924795910 6928990214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
