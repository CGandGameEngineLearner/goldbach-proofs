import GoldbachBand04Common
import GoldbachBand04Shard20_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_16 : Covered 42413581314 42417775618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_17 : Covered 42417775618 42421969922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_18 : Covered 42421969922 42426164226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_19 : Covered 42426164226 42430358530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_20 : Covered 42430358530 42434552834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_21 : Covered 42434552834 42438747138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_22 : Covered 42438747138 42442941442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_23 : Covered 42442941442 42447135746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
