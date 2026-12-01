import Power10Common
import Power10Block04_L0_0
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9600 : Covered 5033164806 5037359110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9608 : Covered 5037359110 5041553414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9616 : Covered 5041553414 5045747718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9624 : Covered 5045747718 5049942022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9632 : Covered 5049942022 5054136326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9640 : Covered 5054136326 5058330630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9648 : Covered 5058330630 5062524934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9656 : Covered 5062524934 5066719238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
