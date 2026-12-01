import Power10Common
import Power10Block06_L0_18
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15552 : Covered 8153726982 8157921286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15560 : Covered 8157921286 8162115590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15568 : Covered 8162115590 8166309894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15576 : Covered 8166309894 8170504198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15584 : Covered 8170504198 8174698502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15592 : Covered 8174698502 8178892806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15600 : Covered 8178892806 8183087110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15608 : Covered 8183087110 8187281414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
