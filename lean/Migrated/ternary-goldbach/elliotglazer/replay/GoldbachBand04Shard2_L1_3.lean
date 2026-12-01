import GoldbachBand04Common
import GoldbachBand04Shard2_L0_3
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_24 : Covered 32783459330 32787653634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_25 : Covered 32787653634 32791847938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_26 : Covered 32791847938 32796042242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_27 : Covered 32796042242 32800236546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_28 : Covered 32800236546 32804430850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_29 : Covered 32804430850 32808625154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_30 : Covered 32808625154 32812819458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_31 : Covered 32812819458 32817013762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
