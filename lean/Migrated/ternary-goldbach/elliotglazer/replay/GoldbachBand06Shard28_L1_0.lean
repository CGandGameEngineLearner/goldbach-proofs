import GoldbachBand06Common
import GoldbachBand06Shard28_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr28_0 : Covered 82611790850 82615985154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_1 : Covered 82615985154 82620179458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_2 : Covered 82620179458 82624373762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_3 : Covered 82624373762 82628568066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_4 : Covered 82628568066 82632762370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_5 : Covered 82632762370 82636956674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_6 : Covered 82636956674 82641150978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_7 : Covered 82641150978 82645345282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
