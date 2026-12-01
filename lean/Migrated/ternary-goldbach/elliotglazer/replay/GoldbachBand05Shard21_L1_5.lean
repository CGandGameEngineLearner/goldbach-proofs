import GoldbachBand05Common
import GoldbachBand05Shard21_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr21_40 : Covered 57546630146 57550824450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_41 : Covered 57550824450 57555018754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_42 : Covered 57555018754 57559213058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_43 : Covered 57559213058 57563407362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_44 : Covered 57563407362 57567601666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_45 : Covered 57567601666 57571795970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_46 : Covered 57571795970 57575990274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_47 : Covered 57575990274 57580184578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
