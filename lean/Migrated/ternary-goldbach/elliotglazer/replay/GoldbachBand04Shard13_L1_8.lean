import GoldbachBand04Common
import GoldbachBand04Shard13_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_64 : Covered 38856811522 38861005826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_65 : Covered 38861005826 38865200130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_66 : Covered 38865200130 38869394434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_67 : Covered 38869394434 38873588738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_68 : Covered 38873588738 38877783042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_69 : Covered 38877783042 38881977346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_70 : Covered 38881977346 38886171650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_71 : Covered 38886171650 38890365954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
