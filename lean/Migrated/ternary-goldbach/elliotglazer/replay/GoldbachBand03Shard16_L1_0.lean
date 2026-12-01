import GoldbachBand03Common
import GoldbachBand03Shard16_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_0 : Covered 30535312386 30539506690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_1 : Covered 30539506690 30543700994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_2 : Covered 30543700994 30547895298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_3 : Covered 30547895298 30552089602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_4 : Covered 30552089602 30556283906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_5 : Covered 30556283906 30560478210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_6 : Covered 30560478210 30564672514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_7 : Covered 30564672514 30568866818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
