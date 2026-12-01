import Power10Common
import Power10Block05_L0_13
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12832 : Covered 6727663622 6731857926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12840 : Covered 6731857926 6736052230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12848 : Covered 6736052230 6740246534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12856 : Covered 6740246534 6744440838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12864 : Covered 6744440838 6748635142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12872 : Covered 6748635142 6752829446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12880 : Covered 6752829446 6757023750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12888 : Covered 6757023750 6761218054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
