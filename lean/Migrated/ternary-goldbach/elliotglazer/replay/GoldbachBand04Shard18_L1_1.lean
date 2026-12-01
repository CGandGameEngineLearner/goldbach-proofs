import GoldbachBand04Common
import GoldbachBand04Shard18_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_8 : Covered 41306285058 41310479362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_9 : Covered 41310479362 41314673666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_10 : Covered 41314673666 41318867970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_11 : Covered 41318867970 41323062274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_12 : Covered 41323062274 41327256578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_13 : Covered 41327256578 41331450882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_14 : Covered 41331450882 41335645186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_15 : Covered 41335645186 41339839490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
