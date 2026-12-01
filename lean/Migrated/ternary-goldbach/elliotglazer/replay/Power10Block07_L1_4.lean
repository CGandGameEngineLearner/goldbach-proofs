import Power10Common
import Power10Block07_L0_4
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part17056 : Covered 8942256134 8946450438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17064 : Covered 8946450438 8950644742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17072 : Covered 8950644742 8954839046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17080 : Covered 8954839046 8959033350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17088 : Covered 8959033350 8963227654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17096 : Covered 8963227654 8967421958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17104 : Covered 8967421958 8971616262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part17112 : Covered 8971616262 8975810566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows17112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
