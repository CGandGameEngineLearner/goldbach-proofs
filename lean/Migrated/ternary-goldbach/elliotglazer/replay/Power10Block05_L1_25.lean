import Power10Common
import Power10Block05_L0_25
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13600 : Covered 7130316806 7134511110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13608 : Covered 7134511110 7138705414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13616 : Covered 7138705414 7142899718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13624 : Covered 7142899718 7147094022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13632 : Covered 7147094022 7151288326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13640 : Covered 7151288326 7155482630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13648 : Covered 7155482630 7159676934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13656 : Covered 7159676934 7163871238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
