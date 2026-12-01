import Power10Common
import Power10Block05_L0_1
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12064 : Covered 6325010438 6329204742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12072 : Covered 6329204742 6333399046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12080 : Covered 6333399046 6337593350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12088 : Covered 6337593350 6341787654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12096 : Covered 6341787654 6345981958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12104 : Covered 6345981958 6350176262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12112 : Covered 6350176262 6354370566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12120 : Covered 6354370566 6358564870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
