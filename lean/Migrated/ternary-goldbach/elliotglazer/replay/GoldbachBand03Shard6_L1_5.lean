import GoldbachBand03Common
import GoldbachBand03Shard6_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_40 : Covered 25334375426 25338569730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_41 : Covered 25338569730 25342764034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_42 : Covered 25342764034 25346958338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_43 : Covered 25346958338 25351152642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_44 : Covered 25351152642 25355346946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_45 : Covered 25355346946 25359541250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_46 : Covered 25359541250 25363735554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_47 : Covered 25363735554 25367929858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
