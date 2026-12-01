import GoldbachBand06Common
import GoldbachBand06Shard5_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_40 : Covered 70431532034 70435726338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_41 : Covered 70435726338 70439920642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_42 : Covered 70439920642 70444114946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_43 : Covered 70444114946 70448309250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_44 : Covered 70448309250 70452503554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_45 : Covered 70452503554 70456697858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_46 : Covered 70456697858 70460892162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_47 : Covered 70460892162 70465086466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
