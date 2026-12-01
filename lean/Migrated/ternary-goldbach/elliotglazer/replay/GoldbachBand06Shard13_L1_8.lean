import GoldbachBand06Common
import GoldbachBand06Shard13_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_64 : Covered 74827162626 74831356930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_65 : Covered 74831356930 74835551234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_66 : Covered 74835551234 74839745538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_67 : Covered 74839745538 74843939842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_68 : Covered 74843939842 74848134146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_69 : Covered 74848134146 74852328450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_70 : Covered 74852328450 74856522754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_71 : Covered 74856522754 74860717058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
