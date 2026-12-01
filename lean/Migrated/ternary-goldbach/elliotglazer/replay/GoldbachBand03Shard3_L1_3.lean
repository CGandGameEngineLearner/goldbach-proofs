import GoldbachBand03Common
import GoldbachBand03Shard3_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_24 : Covered 23656653826 23660848130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_25 : Covered 23660848130 23665042434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_26 : Covered 23665042434 23669236738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_27 : Covered 23669236738 23673431042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_28 : Covered 23673431042 23677625346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_29 : Covered 23677625346 23681819650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_30 : Covered 23681819650 23686013954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_31 : Covered 23686013954 23690208258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
