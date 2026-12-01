import GoldbachBand06Common
import GoldbachBand06Shard16_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_32 : Covered 76303557634 76307751938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_33 : Covered 76307751938 76311946242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_34 : Covered 76311946242 76316140546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_35 : Covered 76316140546 76320334850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_36 : Covered 76320334850 76324529154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_37 : Covered 76324529154 76328723458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_38 : Covered 76328723458 76332917762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_39 : Covered 76332917762 76337112066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
