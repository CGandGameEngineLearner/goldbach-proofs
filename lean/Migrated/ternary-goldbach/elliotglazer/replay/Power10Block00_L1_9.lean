import Power10Common
import Power10Block00_L0_9
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part576 : Covered 301989894 306184198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part584 : Covered 306184198 310378502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part592 : Covered 310378502 314572806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part600 : Covered 314572806 318767110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part608 : Covered 318767110 322961414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part616 : Covered 322961414 327155718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part624 : Covered 327155718 331350022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part632 : Covered 331350022 335544326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
