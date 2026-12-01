import Power10Common
import Power10Block02_L0_29
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6656 : Covered 3489660934 3493855238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6664 : Covered 3493855238 3498049542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6672 : Covered 3498049542 3502243846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6680 : Covered 3502243846 3506438150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6688 : Covered 3506438150 3510632454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6696 : Covered 3510632454 3514826758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6704 : Covered 3514826758 3519021062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6712 : Covered 3519021062 3523215366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
