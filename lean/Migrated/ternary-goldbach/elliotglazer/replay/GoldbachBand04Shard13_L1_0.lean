import GoldbachBand04Common
import GoldbachBand04Shard13_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_0 : Covered 38588376066 38592570370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_1 : Covered 38592570370 38596764674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_2 : Covered 38596764674 38600958978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_3 : Covered 38600958978 38605153282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_4 : Covered 38605153282 38609347586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_5 : Covered 38609347586 38613541890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_6 : Covered 38613541890 38617736194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_7 : Covered 38617736194 38621930498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
