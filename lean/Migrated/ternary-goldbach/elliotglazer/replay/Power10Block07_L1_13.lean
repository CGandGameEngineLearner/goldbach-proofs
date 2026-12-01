import Power10Common
import Power10Block07_L0_13
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17632 : Covered 9244246022 9248440326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17640 : Covered 9248440326 9252634630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17648 : Covered 9252634630 9256828934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17656 : Covered 9256828934 9261023238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17664 : Covered 9261023238 9265217542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17672 : Covered 9265217542 9269411846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17680 : Covered 9269411846 9273606150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17688 : Covered 9273606150 9277800454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
