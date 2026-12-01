import GoldbachBand06Common
import GoldbachBand06Shard23_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_32 : Covered 80061654018 80065848322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_33 : Covered 80065848322 80070042626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_34 : Covered 80070042626 80074236930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_35 : Covered 80074236930 80078431234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_36 : Covered 80078431234 80082625538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_37 : Covered 80082625538 80086819842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_38 : Covered 80086819842 80091014146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_39 : Covered 80091014146 80095208450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
