import GoldbachBand04Common
import GoldbachBand04Shard1_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_40 : Covered 32313697282 32317891586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_41 : Covered 32317891586 32322085890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_42 : Covered 32322085890 32326280194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_43 : Covered 32326280194 32330474498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_44 : Covered 32330474498 32334668802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_45 : Covered 32334668802 32338863106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_46 : Covered 32338863106 32343057410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_47 : Covered 32343057410 32347251714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
