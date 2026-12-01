import GoldbachBand05Common
import GoldbachBand05Shard8_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_32 : Covered 50533753858 50537948162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_33 : Covered 50537948162 50542142466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_34 : Covered 50542142466 50546336770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_35 : Covered 50546336770 50550531074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_36 : Covered 50550531074 50554725378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_37 : Covered 50554725378 50558919682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_38 : Covered 50558919682 50563113986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_39 : Covered 50563113986 50567308290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
