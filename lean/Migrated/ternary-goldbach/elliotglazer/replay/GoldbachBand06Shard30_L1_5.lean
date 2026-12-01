import GoldbachBand06Common
import GoldbachBand06Shard30_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_40 : Covered 83853304834 83857499138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_41 : Covered 83857499138 83861693442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_42 : Covered 83861693442 83865887746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_43 : Covered 83865887746 83870082050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_44 : Covered 83870082050 83874276354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_45 : Covered 83874276354 83878470658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_46 : Covered 83878470658 83882664962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_47 : Covered 83882664962 83886859266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
