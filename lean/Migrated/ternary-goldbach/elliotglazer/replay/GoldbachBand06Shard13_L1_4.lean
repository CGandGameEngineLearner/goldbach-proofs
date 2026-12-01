import GoldbachBand06Common
import GoldbachBand06Shard13_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_32 : Covered 74692944898 74697139202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_33 : Covered 74697139202 74701333506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_34 : Covered 74701333506 74705527810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_35 : Covered 74705527810 74709722114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_36 : Covered 74709722114 74713916418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_37 : Covered 74713916418 74718110722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_38 : Covered 74718110722 74722305026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_39 : Covered 74722305026 74726499330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
