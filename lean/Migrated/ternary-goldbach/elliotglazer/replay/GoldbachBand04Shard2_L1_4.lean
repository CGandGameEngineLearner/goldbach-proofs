import GoldbachBand04Common
import GoldbachBand04Shard2_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_32 : Covered 32817013762 32821208066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_33 : Covered 32821208066 32825402370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_34 : Covered 32825402370 32829596674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_35 : Covered 32829596674 32833790978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_36 : Covered 32833790978 32837985282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_37 : Covered 32837985282 32842179586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_38 : Covered 32842179586 32846373890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_39 : Covered 32846373890 32850568194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
