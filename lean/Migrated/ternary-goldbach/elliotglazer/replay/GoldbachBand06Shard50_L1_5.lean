import GoldbachBand06Common
import GoldbachBand06Shard50_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr50_40 : Covered 94590723074 94594917378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_41 : Covered 94594917378 94599111682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_42 : Covered 94599111682 94603305986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_43 : Covered 94603305986 94607500290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_44 : Covered 94607500290 94611694594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_45 : Covered 94611694594 94615888898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_46 : Covered 94615888898 94620083202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_47 : Covered 94620083202 94624277506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
