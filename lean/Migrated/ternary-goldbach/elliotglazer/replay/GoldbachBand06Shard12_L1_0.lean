import GoldbachBand06Common
import GoldbachBand06Shard12_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_0 : Covered 74021856258 74026050562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_1 : Covered 74026050562 74030244866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_2 : Covered 74030244866 74034439170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_3 : Covered 74034439170 74038633474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_4 : Covered 74038633474 74042827778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_5 : Covered 74042827778 74047022082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_6 : Covered 74047022082 74051216386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_7 : Covered 74051216386 74055410690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
