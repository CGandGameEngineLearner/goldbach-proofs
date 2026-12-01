import GoldbachBand02Common
import GoldbachBand02Shard10_L0_0
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_0 : Covered 20871635970 20875830274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_1 : Covered 20875830274 20880024578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_2 : Covered 20880024578 20884218882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_3 : Covered 20884218882 20888413186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_4 : Covered 20888413186 20892607490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_5 : Covered 20892607490 20896801794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_6 : Covered 20896801794 20900996098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_7 : Covered 20900996098 20905190402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
