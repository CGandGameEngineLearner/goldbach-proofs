import GoldbachBand04Common
import GoldbachBand04Shard11_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_40 : Covered 37682406402 37686600706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_41 : Covered 37686600706 37690795010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_42 : Covered 37690795010 37694989314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_43 : Covered 37694989314 37699183618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_44 : Covered 37699183618 37703377922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_45 : Covered 37703377922 37707572226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_46 : Covered 37707572226 37711766530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_47 : Covered 37711766530 37715960834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
