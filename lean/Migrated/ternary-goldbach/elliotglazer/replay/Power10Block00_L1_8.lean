import Power10Common
import Power10Block00_L0_8
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part512 : Covered 268435462 272629766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part520 : Covered 272629766 276824070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part528 : Covered 276824070 281018374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part536 : Covered 281018374 285212678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part544 : Covered 285212678 289406982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part552 : Covered 289406982 293601286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part560 : Covered 293601286 297795590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part568 : Covered 297795590 301989894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
