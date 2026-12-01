import GoldbachBand02Common
import GoldbachBand02Shard11_L0_1
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_8 : Covered 21442061314 21446255618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_9 : Covered 21446255618 21450449922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_10 : Covered 21450449922 21454644226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_11 : Covered 21454644226 21458838530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_12 : Covered 21458838530 21463032834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_13 : Covered 21463032834 21467227138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_14 : Covered 21467227138 21471421442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_15 : Covered 21471421442 21475615746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
