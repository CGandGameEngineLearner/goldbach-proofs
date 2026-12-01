import GoldbachBand04Common
import GoldbachBand04Shard22_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_0 : Covered 43420214274 43424408578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_1 : Covered 43424408578 43428602882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_2 : Covered 43428602882 43432797186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_3 : Covered 43432797186 43436991490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_4 : Covered 43436991490 43441185794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_5 : Covered 43441185794 43445380098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_6 : Covered 43445380098 43449574402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_7 : Covered 43449574402 43453768706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
