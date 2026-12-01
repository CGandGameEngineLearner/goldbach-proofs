import GoldbachBand06Common
import GoldbachBand06Shard30_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_32 : Covered 83819750402 83823944706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_33 : Covered 83823944706 83828139010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_34 : Covered 83828139010 83832333314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_35 : Covered 83832333314 83836527618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_36 : Covered 83836527618 83840721922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_37 : Covered 83840721922 83844916226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_38 : Covered 83844916226 83849110530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_39 : Covered 83849110530 83853304834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
