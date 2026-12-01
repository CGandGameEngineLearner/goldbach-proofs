import GoldbachBand05Common
import GoldbachBand05Shard20_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_80 : Covered 57177531394 57181725698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_81 : Covered 57181725698 57185920002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_82 : Covered 57185920002 57190114306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_83 : Covered 57190114306 57194308610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_84 : Covered 57194308610 57198502914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_85 : Covered 57198502914 57202697218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_86 : Covered 57202697218 57206891522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_87 : Covered 57206891522 57211085826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
