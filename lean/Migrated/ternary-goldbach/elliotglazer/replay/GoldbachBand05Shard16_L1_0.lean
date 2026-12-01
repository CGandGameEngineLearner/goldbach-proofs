import GoldbachBand05Common
import GoldbachBand05Shard16_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_0 : Covered 54694503426 54698697730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_1 : Covered 54698697730 54702892034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_2 : Covered 54702892034 54707086338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_3 : Covered 54707086338 54711280642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_4 : Covered 54711280642 54715474946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_5 : Covered 54715474946 54719669250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_6 : Covered 54719669250 54723863554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_7 : Covered 54723863554 54728057858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
