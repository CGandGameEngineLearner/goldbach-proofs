import GoldbachBand03Common
import GoldbachBand03Shard12_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_64 : Covered 28656264194 28660458498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_65 : Covered 28660458498 28664652802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_66 : Covered 28664652802 28668847106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_67 : Covered 28668847106 28673041410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_68 : Covered 28673041410 28677235714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_69 : Covered 28677235714 28681430018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_70 : Covered 28681430018 28685624322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_71 : Covered 28685624322 28689818626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
