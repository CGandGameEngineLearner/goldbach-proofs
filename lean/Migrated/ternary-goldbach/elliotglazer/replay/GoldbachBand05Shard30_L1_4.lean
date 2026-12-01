import GoldbachBand05Common
import GoldbachBand05Shard30_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_32 : Covered 62344913922 62349108226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_33 : Covered 62349108226 62353302530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_34 : Covered 62353302530 62357496834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_35 : Covered 62357496834 62361691138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_36 : Covered 62361691138 62365885442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_37 : Covered 62365885442 62370079746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_38 : Covered 62370079746 62374274050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_39 : Covered 62374274050 62378468354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
