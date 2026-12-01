import GoldbachBand03Common
import GoldbachBand03Shard15_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_0 : Covered 29998441474 30002635778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_1 : Covered 30002635778 30006830082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_2 : Covered 30006830082 30011024386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_3 : Covered 30011024386 30015218690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_4 : Covered 30015218690 30019412994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_5 : Covered 30019412994 30023607298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_6 : Covered 30023607298 30027801602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_7 : Covered 30027801602 30031995906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
