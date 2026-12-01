import GoldbachBand04Common
import GoldbachBand04Shard15_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_64 : Covered 39930553346 39934747650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_65 : Covered 39934747650 39938941954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_66 : Covered 39938941954 39943136258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_67 : Covered 39943136258 39947330562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_68 : Covered 39947330562 39951524866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_69 : Covered 39951524866 39955719170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_70 : Covered 39955719170 39959913474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_71 : Covered 39959913474 39964107778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
