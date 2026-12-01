import GoldbachBand05Common
import GoldbachBand05Shard18_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_0 : Covered 55768245250 55772439554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_1 : Covered 55772439554 55776633858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_2 : Covered 55776633858 55780828162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_3 : Covered 55780828162 55785022466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_4 : Covered 55785022466 55789216770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_5 : Covered 55789216770 55793411074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_6 : Covered 55793411074 55797605378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_7 : Covered 55797605378 55801799682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
