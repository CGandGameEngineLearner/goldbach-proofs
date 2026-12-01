import Power10Common
import Power10Block07_L0_7
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17248 : Covered 9042919430 9047113734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17256 : Covered 9047113734 9051308038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17264 : Covered 9051308038 9055502342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17272 : Covered 9055502342 9059696646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17280 : Covered 9059696646 9063890950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17288 : Covered 9063890950 9068085254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17296 : Covered 9068085254 9072279558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17304 : Covered 9072279558 9076473862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
