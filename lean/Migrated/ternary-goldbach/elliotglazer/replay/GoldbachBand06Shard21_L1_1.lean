import GoldbachBand06Common
import GoldbachBand06Shard21_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr21_8 : Covered 78887248898 78891443202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_9 : Covered 78891443202 78895637506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_10 : Covered 78895637506 78899831810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_11 : Covered 78899831810 78904026114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_12 : Covered 78904026114 78908220418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_13 : Covered 78908220418 78912414722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_14 : Covered 78912414722 78916609026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_15 : Covered 78916609026 78920803330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
