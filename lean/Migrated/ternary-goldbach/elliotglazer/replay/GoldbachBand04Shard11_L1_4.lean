import GoldbachBand04Common
import GoldbachBand04Shard11_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_32 : Covered 37648851970 37653046274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_33 : Covered 37653046274 37657240578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_34 : Covered 37657240578 37661434882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_35 : Covered 37661434882 37665629186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_36 : Covered 37665629186 37669823490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_37 : Covered 37669823490 37674017794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_38 : Covered 37674017794 37678212098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_39 : Covered 37678212098 37682406402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
