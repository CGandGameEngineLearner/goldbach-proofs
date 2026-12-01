import GoldbachBand05Common
import GoldbachBand05Shard15_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_40 : Covered 54325404674 54329598978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_41 : Covered 54329598978 54333793282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_42 : Covered 54333793282 54337987586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_43 : Covered 54337987586 54342181890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_44 : Covered 54342181890 54346376194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_45 : Covered 54346376194 54350570498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_46 : Covered 54350570498 54354764802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_47 : Covered 54354764802 54358959106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
