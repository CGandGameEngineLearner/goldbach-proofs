import GoldbachBand03Common
import GoldbachBand03Shard13_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_80 : Covered 29260243970 29264438274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_81 : Covered 29264438274 29268632578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_82 : Covered 29268632578 29272826882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_83 : Covered 29272826882 29277021186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_84 : Covered 29277021186 29281215490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_85 : Covered 29281215490 29285409794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_86 : Covered 29285409794 29289604098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_87 : Covered 29289604098 29293798402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
