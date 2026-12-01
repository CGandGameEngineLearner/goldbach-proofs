import GoldbachBand01Common
import GoldbachBand01Shard3_L0_5
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_40 : Covered 12986344450 12990538754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_41 : Covered 12990538754 12994733058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_42 : Covered 12994733058 12998927362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_43 : Covered 12998927362 13003121666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_44 : Covered 13003121666 13007315970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_45 : Covered 13007315970 13011510274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_46 : Covered 13011510274 13015704578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_47 : Covered 13015704578 13019898882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
