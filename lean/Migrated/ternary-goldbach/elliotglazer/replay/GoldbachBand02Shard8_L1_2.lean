import GoldbachBand02Common
import GoldbachBand02Shard8_L0_2
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_16 : Covered 19865003010 19869197314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_17 : Covered 19869197314 19873391618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_18 : Covered 19873391618 19877585922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_19 : Covered 19877585922 19881780226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_20 : Covered 19881780226 19885974530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_21 : Covered 19885974530 19890168834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_22 : Covered 19890168834 19894363138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_23 : Covered 19894363138 19898557442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
