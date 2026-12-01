import GoldbachBand02Common
import GoldbachBand02Shard8_L0_4
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_32 : Covered 19932111874 19936306178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_33 : Covered 19936306178 19940500482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_34 : Covered 19940500482 19944694786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_35 : Covered 19944694786 19948889090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_36 : Covered 19948889090 19953083394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_37 : Covered 19953083394 19957277698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_38 : Covered 19957277698 19961472002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_39 : Covered 19961472002 19965666306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
