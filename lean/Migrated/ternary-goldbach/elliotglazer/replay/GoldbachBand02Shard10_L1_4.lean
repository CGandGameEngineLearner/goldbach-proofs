import GoldbachBand02Common
import GoldbachBand02Shard10_L0_4
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_32 : Covered 21005853698 21010048002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_33 : Covered 21010048002 21014242306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_34 : Covered 21014242306 21018436610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_35 : Covered 21018436610 21022630914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_36 : Covered 21022630914 21026825218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_37 : Covered 21026825218 21031019522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_38 : Covered 21031019522 21035213826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_39 : Covered 21035213826 21039408130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
