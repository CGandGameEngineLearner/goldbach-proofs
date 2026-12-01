import GoldbachBand03Common
import GoldbachBand03Shard13_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_40 : Covered 29092471810 29096666114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_41 : Covered 29096666114 29100860418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_42 : Covered 29100860418 29105054722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_43 : Covered 29105054722 29109249026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_44 : Covered 29109249026 29113443330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_45 : Covered 29113443330 29117637634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_46 : Covered 29117637634 29121831938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_47 : Covered 29121831938 29126026242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
