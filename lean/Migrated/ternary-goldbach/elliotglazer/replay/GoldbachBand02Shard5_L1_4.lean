import GoldbachBand02Common
import GoldbachBand02Shard5_L0_4
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_32 : Covered 18321499138 18325693442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_33 : Covered 18325693442 18329887746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_34 : Covered 18329887746 18334082050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_35 : Covered 18334082050 18338276354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_36 : Covered 18338276354 18342470658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_37 : Covered 18342470658 18346664962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_38 : Covered 18346664962 18350859266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_39 : Covered 18350859266 18355053570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
