import GoldbachBand04Common
import GoldbachBand04Shard18_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_40 : Covered 41440502786 41444697090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_41 : Covered 41444697090 41448891394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_42 : Covered 41448891394 41453085698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_43 : Covered 41453085698 41457280002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_44 : Covered 41457280002 41461474306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_45 : Covered 41461474306 41465668610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_46 : Covered 41465668610 41469862914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_47 : Covered 41469862914 41474057218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
